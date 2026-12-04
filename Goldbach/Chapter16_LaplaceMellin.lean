import Goldbach.Definitions
import Goldbach.Chapter14_Vaughan
import Goldbach.Chapter14b_Lambda1Mean
import Goldbach.Chapter13a_MajorArcUtility
import Goldbach.Chapter6_MainTermIdentity
import Goldbach.Chapter12_MajorArcEstimate
import Goldbach.Chapter11_MajorArcExpansion
import Goldbach.Chapter17_Ramanujan
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Chapter 16: The Structure of Type II and the Laplace–Mellin Duality

Objects of Chapter 16: the Type II objects V^{(3,1)}, C^{(3,3)}
(Definition 16.1), the spectral representation (Theorem 16.2), the
Laplace–Mellin duality of additive convolutions (Theorem 16.4), and the
Mellin–Barnes form (Corollary 16.6).
-/

open scoped BigOperators

noncomputable section

/-- V^{(3,1)} = ∫_m F3 E1 e(-N alpha) dalpha = V_m^{(3,1)} (Definition 16.1). -/
def V31 (N : ℕ) : ℂ := VminComp (majorArcs N) N 3 1

/-- C^{(3,3)} = ∫_m F3^2 e(-N alpha) dalpha = C_m^{(3,3)} (Definition 16.1). -/
def C33 (N : ℕ) : ℂ := CminComp (majorArcs N) N 3 3

/-- r(k) = sum_{p + n = N + k, p prime ≤ N, n ≤ N} rho_p Lambda3(n) (Definition 16.2, (16.2)).
    Both indices are restricted to `≤ N`, matching the supports of `F3` (n ≤ N) and `E1` (p ≤ N). -/
def rConv (N : ℕ) (k : ℤ) : ℂ :=
  ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ ((N : ℤ) + k).toNat - p ≤ N),
    (weight N p : ℂ) * (vaughanLambda3 N (((N : ℤ) + k).toNat - p) : ℂ)

/-- The additive convolution c_M^{(3,1)} = sum_{m+n=M} Lambda3(m) rho_n (Definition 16.1). -/
def c31Conv (N : ℕ) (M : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (M + 1), (vaughanLambda3 N m : ℂ) * (weight N (M - m) : ℂ)

/-- The Type II weight `ρ_n`, restricted to primes: `ρ_n = weight N n` if `n` is prime, else `0`
    (Definition 16.1; the weight is only active on primes). -/
def rhoWeight (N : ℕ) (n : ℕ) : ℂ :=
  if n.Prime then (weight N n : ℂ) else 0

/-- The Laplace sum E1(t) = sum_{1≤p≤N} ρ_p e^{-pt} (Definition 16.4). -/
def E1t (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, rhoWeight N n * Complex.exp (-((n : ℝ) * t))

/-- The Laplace sum L3(t) = sum_{1≤n≤N} Lambda3(n) e^{-nt} (Definition 16.4). -/
def L3t (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (vaughanLambda3 N n : ℂ) * Complex.exp (-((n : ℝ) * t))

/-- The Gamma function `Γ(s)` (mathlib's `Gamma`). -/
def gammaFunc : ℂ → ℂ := Complex.Gamma

/-- The Dirichlet series of the additive convolution, C(s) = sum_M c_M M^{-s} (Theorem 16.4). -/
def dirichletSeriesOfConv (a b : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' M, (∑ m ∈ Finset.range (M + 1), a m * b (M - m)) * (M : ℂ) ^ (-s)

/-- The Laplace series A(t) = sum_n a_n e^{-nt} of a sequence a. -/
def laplaceSeries (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑' n, a n * Complex.exp (-(n : ℝ) * t)

/-- The Mellin transform M[f](s) = ∫_0^∞ t^{s-1} f(t) dt. -/
def mellinTransform (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * f t

/-- `D_{3,1}(s) = ∑_{m,n ≤ N} Λ₃(m) ρ_n (m+n)^{-s}` (Definition 16.4, (16.5); the double-sum form
    of the additive-convolution Dirichlet series, on the positive indices `Icc 1 N`). -/
def D31 (N : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
    (vaughanLambda3 N p.1 : ℂ) * rhoWeight N p.2 * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)

/-- `D_{3,3}(s) = ∑_{m,n ≤ N} Λ₃(m) Λ₃(n) (m+n)^{-s}` (Definition 16.4, (16.6)). -/
def D33 (N : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
    (vaughanLambda3 N p.1 : ℂ) * (vaughanLambda3 N p.2 : ℂ) * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)

/-- `e(x)·e(-x) = 1`. -/
lemma e_mul_neg_one (x : ℝ) : e x * e (-x) = 1 := by
  rw [e_add]
  simp [e]

/-- `α ↦ c·e(Mα)` is integrable on the (bounded) minor arcs: continuous on `Icc 0 1`, hence
    integrable on any subset. -/
lemma integrableOn_char (𝔐 : Set ℝ) (c : ℂ) (M : ℝ) :
    MeasureTheory.IntegrableOn (fun α : ℝ => c * e (M * α)) (Set.Icc 0 1 \ 𝔐) := by
  have hcont : Continuous (fun α : ℝ => c * e (M * α)) := by
    exact continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
  have hI : MeasureTheory.IntegrableOn (fun α : ℝ => c * e (M * α)) (Set.Icc (0 : ℝ) 1) :=
    ContinuousOn.integrableOn_Icc hcont.continuousOn
  exact hI.mono (by intro x hx; exact hx.1) (by measurability)

/-- Fubini for the minor-arc integral: `∫_m (∑_i c_i e(M_i α)) dα = ∑_i c_i ∫_m e(M_i α) dα`. -/
lemma minorArcIntegral_finset_sum {ι : Type*} (𝔐 : Set ℝ) (s : Finset ι) (c : ι → ℂ) (M : ι → ℝ) :
    minorArcIntegral 𝔐 (fun α => ∑ i ∈ s, c i * e (M i * α)) =
      ∑ i ∈ s, c i * minorArcIntegral 𝔐 (fun α => e (M i * α)) := by
  unfold minorArcIntegral
  rw [MeasureTheory.integral_finsetSum s]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [MeasureTheory.integral_const_mul]
  · intro i hi
    exact integrableOn_char 𝔐 (c i) (M i)

/-- `Λ₃(0) = 0` (the divisor-sum range `range(0+1)={0}` is filtered out by `U < d`). -/
lemma vaughanLambda3_zero (N : ℕ) : vaughanLambda3 N 0 = 0 := by
  unfold vaughanLambda3
  have hpos : 0 ≤ vaughanU N := by
    unfold vaughanU
    exact Real.sqrt_nonneg _
  have hneg : ¬ vaughanU N < 0 := by linarith
  apply Finset.sum_eq_zero
  intro d hd
  exfalso
  have hmem := Finset.mem_filter.mp hd
  have hd0 : d = 0 := by
    have : d ∈ Finset.range (0 + 1) := hmem.1
    simp at this
    omega
  have hlt : vaughanU N < (d : ℝ) := hmem.2.2
  subst d
  exact hneg (by simpa using hlt)

/-- `ρ₀ = 0` (0 is not prime). -/
lemma rhoWeight_zero (N : ℕ) : rhoWeight N 0 = 0 := by
  unfold rhoWeight
  norm_num

/-- The coefficient of `exp_sum_convolution` matches `rConv`: `∑_m Λ₃(m) ρ_{k-m} = r(k-N)`. -/
lemma rConv_eq_sum (N k : ℕ) :
    (∑ m ∈ (Finset.range (N+1)).filter (fun m => m ≤ k ∧ k - m ≤ N),
      (vaughanLambda3 N m : ℂ) * rhoWeight N (k - m)) =
      rConv N ((k : ℤ) - (N : ℤ)) := by
  unfold rConv rhoWeight
  rw [show ((N : ℤ) + ((k : ℤ) - (N : ℤ))).toNat = k from by
    rw [show ((N : ℤ) + ((k : ℤ) - (N : ℤ))) = (k : ℤ) from by ring]
    simp]
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have hphantom :
    (∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ k - p ≤ N),
        (weight N p : ℂ) * (vaughanLambda3 N (k - p) : ℂ)) =
    (∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ k - p ≤ N ∧ p ≤ k),
        (weight N p : ℂ) * (vaughanLambda3 N (k - p) : ℂ)) := by
    calc
      (∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ k - p ≤ N),
          (weight N p : ℂ) * (vaughanLambda3 N (k - p) : ℂ)) =
        (∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ k - p ≤ N),
          (if p ≤ k then (weight N p : ℂ) * (vaughanLambda3 N (k - p) : ℂ) else 0)) := by
            apply Finset.sum_congr rfl
            intro p hp
            by_cases hpk : p ≤ k
            · simp [hpk]
            · have hk0 : k - p = 0 := Nat.sub_eq_zero_of_le (by omega : k ≤ p)
              simp [hpk, hk0, vaughanLambda3_zero N]
      _ = (∑ p ∈ ((Finset.range (N+1)).filter (fun p => p.Prime ∧ k - p ≤ N)).filter (fun p => p ≤ k),
          (weight N p : ℂ) * (vaughanLambda3 N (k - p) : ℂ)) := by
            rw [← Finset.sum_filter]
      _ = (∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ k - p ≤ N ∧ p ≤ k),
          (weight N p : ℂ) * (vaughanLambda3 N (k - p) : ℂ)) := by
            congr 1
            ext p
            simp [Finset.mem_filter, and_assoc]
  rw [hphantom]
  refine Finset.sum_bij (fun m _ => k - m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Nat.lt_succ_of_le hm.1.2.2
    · exact hm.2
    · rw [Nat.sub_sub_self hm.1.2.1]; exact Nat.le_of_lt_succ hm.1.1
    · omega
  · intro m₁ hm₁ m₂ hm₂ h
    simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    refine ⟨k - p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · exact Nat.lt_succ_of_le hp.2.2.1
        · exact ⟨by omega, by rw [Nat.sub_sub_self hp.2.2.2]; exact Nat.le_of_lt_succ hp.1⟩
      · rw [Nat.sub_sub_self hp.2.2.2]; exact hp.2.1
    · rw [Nat.sub_sub_self hp.2.2.2]
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    rw [Nat.sub_sub_self hm.1.2.1]
    ring

/-- `E1(α) = ∑_{n≤N} ρ_n e(nα)` (the prime-filtered weight is exactly `rhoWeight`). -/
lemma E1_eq_sum_rho (N : ℕ) (α : ℝ) :
    E1 N α = ∑ n ∈ Finset.range (N+1), rhoWeight N n * e (α * (n : ℝ)) := by
  unfold E1 rhoWeight
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]

/-- The spectral reindexing specialized to F3, E1, rConv: `F3·E1·e(−Nα) = ∑_k r(k−N) e((k−N)α)`. -/
lemma F3_E1_e_reindex (N : ℕ) (α : ℝ) :
    F3 N α * E1 N α * e (-(N : ℝ) * α) =
      ∑ k ∈ Finset.range (2*N + 1),
        rConv N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
  unfold F3
  rw [E1_eq_sum_rho N α]
  rw [show e (-(N : ℝ) * α) = e (-((N : ℝ) * α)) from by congr 1; exact neg_mul (N : ℝ) α]
  rw [exp_sum_convolution N (fun m => (vaughanLambda3 N m : ℂ)) (rhoWeight N) α]
  rw [Finset.sum_filter]
  simp_rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_filter]
  rw [← Finset.sum_mul]
  rw [rConv_eq_sum N k]
  apply congr_arg (fun z : ℝ => rConv N ((k : ℤ) - (N : ℤ)) * e z)
  push_cast
  ring

/-- Theorem 16.2 (spectral representation, complex form): `V^{(3,1)} = ∑_k κ(k) r(k)` with the
    complex κ (the real-part reduction to `kappa` is Theorem 17.1). -/
theorem spectral_representation_complex (N : ℕ) :
    V31 N = ∑ k ∈ Finset.range (2*N + 1),
      kappaComplex N ((k : ℤ) - (N : ℤ)) * rConv N ((k : ℤ) - (N : ℤ)) := by
  calc
    V31 N = minorArcIntegral (majorArcs N) (fun α => F3 N α * E1 N α * e (-(N : ℝ) * α)) := by
      unfold V31 VminComp vaughanF_component vaughanE_component
      simp only [if_true]
      rfl
    _ = minorArcIntegral (majorArcs N) (fun α =>
        ∑ k ∈ Finset.range (2*N + 1),
          rConv N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α)) := by
      congr 1
      funext α
      exact F3_E1_e_reindex N α
    _ = ∑ k ∈ Finset.range (2*N + 1),
        rConv N ((k : ℤ) - (N : ℤ)) *
          (minorArcIntegral (majorArcs N) (fun α => e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α))) := by
      rw [minorArcIntegral_finset_sum (majorArcs N) (Finset.range (2*N + 1))
        (fun k => rConv N ((k : ℤ) - (N : ℤ))) (fun k => (((k : ℤ) - (N : ℤ) : ℤ) : ℝ))]
    _ = ∑ k ∈ Finset.range (2*N + 1),
        kappaComplex N ((k : ℤ) - (N : ℤ)) * rConv N ((k : ℤ) - (N : ℤ)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [mul_comm]
      rfl

/-- Theorem 16.2 (spectral representation): `V^{(3,1)} = ∑_k κ(k) r(k)`, where
    `κ(k) = ∫_m e(kα)dα` is the *complex* minor-arc Fourier coefficient (the paper's Theorem 16.2;
    the real-part form `κ = ∫_m (e(kα)).re` follows from Theorem 17.1). -/
theorem spectral_representation (N : ℕ) :
    V31 N = ∑ k ∈ Finset.range (2 * N + 1),
      kappaComplex N ((k : ℤ) - (N : ℤ)) * rConv N ((k : ℤ) - (N : ℤ)) := by
  exact spectral_representation_complex N

/-- `Λ₁(0) = 0` (the divisor-sum range `range(0+1)={0}` contributes `μ(0)=0`). -/
lemma vaughanLambda1_zero (N : ℕ) : vaughanLambda1 N 0 = 0 := by
  unfold vaughanLambda1
  simp

/-- Lemma 15.7a (proved in `Chapter14b_Lambda1Mean`): the mean value of `Λ₁`,
    `(∑_{n≤N} Λ₁(n))/N → 1`. Input to the classical arithmetic count of Lemma 16.2a. -/
theorem vaughanLambda1_mean :
    Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.range (N + 1), vaughanLambda1 N n) / (N : ℝ)) Filter.atTop (nhds 1) :=
  sum_vaughanLambda1_eq

/-- The (1,1) convolution coefficient `r₁(k) = ∑_{m+n=N+k, m,n≤N} Λ₁(m)Λ₁(n)` (Lemma 16.2a). -/
def rConv11 (N : ℕ) (k : ℤ) : ℂ :=
  ∑ m ∈ (Finset.range (N + 1)).filter (fun m => ((N : ℤ) + k).toNat - m ≤ N),
    (vaughanLambda1 N m : ℂ) * (vaughanLambda1 N (((N : ℤ) + k).toNat - m) : ℂ)

/-- `rConv11 N 0` is the complexification of the additive convolution `(Λ₁*Λ₁)(N)`. -/
lemma rConv11_zero_eq (N : ℕ) :
    rConv11 N 0 = ((∑ m ∈ Finset.range (N + 1), vaughanLambda1 N m * vaughanLambda1 N (N - m) : ℝ) : ℂ) := by
  unfold rConv11
  have hM : ((N : ℤ) + 0).toNat = N := by omega
  simp only [hM]
  rw [Finset.filter_true_of_mem (fun m hm => by
    rw [Finset.mem_range] at hm
    omega)]
  push_cast
  rfl

/-- Layer-1 expansion: the additive convolution `(Λ₁*Λ₁)(N)` as a Möbius double sum. -/
lemma rConv11_zero_double_sum (N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), vaughanLambda1 N m * vaughanLambda1 N (N - m))
      = ∑ m ∈ Finset.range (N + 1),
          ∑ d ∈ (Finset.range (m+1)).filter (fun d => d ∣ m ∧ (d:ℝ) ≤ vaughanU N),
            ∑ e ∈ (Finset.range (N-m+1)).filter (fun e => e ∣ (N-m) ∧ (e:ℝ) ≤ vaughanU N),
              moebius d * moebius e * (Real.log ((m/d:ℕ):ℝ) * Real.log (((N-m)/e:ℕ):ℝ)) := by
  apply Finset.sum_congr rfl
  intro m hm
  exact vaughanLambda1_mul_expand N m (N - m)

/-- `Σ_{n≤N} τ(n)² ≤ N·L³` where `L = 1 + log(N+2)` (log-uniform form of `sum_tau_sq_le`). -/
lemma sum_tau_sq_le_log (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), ((n.divisors.card : ℕ) : ℝ)^2)
      ≤ (N : ℝ) * (1 + Real.log ((N : ℝ) + 2))^3 := by
  have h := sum_tau_sq_le N
  have hlog : Real.log (((N + 1 : ℕ)) : ℝ) ≤ Real.log ((N : ℝ) + 2) := by
    apply Real.log_le_log
    · push_cast; positivity
    · push_cast; linarith
  have hL : (1 + Real.log (((N + 1 : ℕ)) : ℝ)) ≤ (1 + Real.log ((N : ℝ) + 2)) := by linarith
  have hLnonneg : 0 ≤ (1 + Real.log ((N : ℝ) + 2)) := by
    have : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
    linarith
  calc (∑ n ∈ Finset.range (N + 1), ((n.divisors.card : ℕ) : ℝ)^2)
      ≤ (N : ℝ) * (1 + Real.log (((N + 1 : ℕ)) : ℝ))^3 := h
    _ ≤ (N : ℝ) * (1 + Real.log ((N : ℝ) + 2))^3 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ _ hL
        have : 0 ≤ Real.log (((N + 1 : ℕ)) : ℝ) := Real.log_nonneg (by push_cast; linarith)
        linarith

/-- `Σ_{n≤2N} τ(n)² ≤ 16·N·L³` with `L = 1+log(N+2)`. -/
lemma sum_tau_sq_le_log_two (N : ℕ) :
    (∑ n ∈ Finset.range (2 * N + 1), ((n.divisors.card : ℕ) : ℝ)^2)
      ≤ 16 * (N : ℝ) * (1 + Real.log ((N : ℝ) + 2))^3 := by
  set L := 1 + Real.log ((N : ℝ) + 2) with hL
  have hL1 : 1 ≤ L := by
    rw [hL]
    have : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
    linarith
  have h := sum_tau_sq_le (2 * N)
  have h' : (∑ n ∈ Finset.range (2 * N + 1), ((n.divisors.card : ℕ) : ℝ)^2)
      ≤ ((2 * N : ℕ) : ℝ) * (1 + Real.log (((2*N : ℕ) : ℝ) + 1))^3 := by
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hL2 : (1 + Real.log (((2*N : ℕ)) + 1)) ≤ 2 * L := by
    rw [hL]
    have hcast : ((2*N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    rw [hcast]
    have hlog : Real.log (2 * (N : ℝ) + 1) ≤ Real.log (2 * ((N : ℝ) + 2)) := by
      apply Real.log_le_log
      · positivity
      · linarith
    have hlog2 : Real.log (2 * ((N : ℝ) + 2)) = Real.log 2 + Real.log ((N : ℝ) + 2) := by
      rw [Real.log_mul (by norm_num) (by linarith)]
    have hlog2le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    linarith
  have hLnonneg : 0 ≤ 1 + Real.log (((2*N : ℕ)) + 1) := by
    have : 0 ≤ Real.log (((2*N : ℕ)) + 1 : ℝ) := Real.log_nonneg (by push_cast; linarith)
    linarith
  calc (∑ n ∈ Finset.range (2 * N + 1), ((n.divisors.card : ℕ) : ℝ)^2)
      ≤ ((2 * N : ℕ) : ℝ) * (1 + Real.log (((2*N : ℕ) : ℝ) + 1))^3 := h'
    _ ≤ ((2 * N : ℕ) : ℝ) * (2 * L)^3 := by
        apply mul_le_mul_of_nonneg_left
        · exact pow_le_pow_left₀ hLnonneg hL2 3
        · positivity
    _ = 16 * (N : ℝ) * L^3 := by
        have : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
        rw [this]; ring

/-- `Σ_m τ(m)τ(M−m) ≤ 12·N·L³` on the truncated index set, via `2ab ≤ a²+b²`. -/
lemma sum_tau_mul_tau_le (N M : ℕ) (hM : M ≤ 2 * N) :
    (∑ m ∈ (Finset.range (N + 1)).filter (fun m => M - m ≤ N),
        ((m.divisors.card : ℝ) * ((M-m).divisors.card : ℝ)))
      ≤ 12 * (N : ℝ) * (1 + Real.log ((N : ℝ) + 2)) ^ 3 := by
  set S := (Finset.range (N + 1)).filter (fun m => M - m ≤ N) with hS
  set L := 1 + Real.log ((N : ℝ) + 2) with hL
  have hA : (∑ m ∈ S, (m.divisors.card : ℝ)^2) ≤ (N : ℝ) * L^3 := by
    calc (∑ m ∈ S, (m.divisors.card : ℝ)^2)
        ≤ ∑ n ∈ Finset.range (N + 1), ((n.divisors.card : ℕ) : ℝ)^2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            rw [Finset.mem_filter] at hx
            exact hx.1
          · intro x hx _
            positivity
      _ ≤ (N : ℝ) * L^3 := sum_tau_sq_le_log N
  have hB : (∑ m ∈ S, ((M-m).divisors.card : ℝ)^2) ≤ 16 * (N : ℝ) * L^3 := by
    have hfilter : (∑ m ∈ S, ((M-m).divisors.card : ℝ)^2)
        = ∑ m ∈ S.filter (fun m => m ≤ M), ((M-m).divisors.card : ℝ)^2 := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro x hx hxnot
      rw [Finset.mem_filter] at hxnot
      have hxM : ¬ x ≤ M := fun h => hxnot ⟨hx, h⟩
      have hzero : M - x = 0 := by omega
      simp [hzero]
    rw [hfilter]
    have hmap : ∀ m ∈ S.filter (fun m => m ≤ M), (M - m) ∈ Finset.range (2 * N + 1) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hm
      obtain ⟨⟨hmm, hMm⟩, hmM⟩ := hm
      rw [Finset.mem_range]
      omega
    have hinj : ∀ m1 ∈ S.filter (fun m => m ≤ M), ∀ m2 ∈ S.filter (fun m => m ≤ M),
        M - m1 = M - m2 → m1 = m2 := by
      intro m1 hm1 m2 hm2 h
      rw [Finset.mem_filter] at hm1 hm2
      omega
    calc (∑ m ∈ S.filter (fun m => m ≤ M), ((M-m).divisors.card : ℝ)^2)
        = ∑ n ∈ (S.filter (fun m => m ≤ M)).image (fun m => M - m),
            ((n.divisors.card : ℝ)^2) := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ n ∈ Finset.range (2 * N + 1), ((n.divisors.card : ℝ)^2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            rw [Finset.mem_image] at hx
            obtain ⟨m, hm, rfl⟩ := hx
            exact hmap m hm
          · intro x hx _
            positivity
      _ ≤ 16 * (N : ℝ) * L^3 := sum_tau_sq_le_log_two N
  calc (∑ m ∈ S, ((m.divisors.card : ℝ) * ((M-m).divisors.card : ℝ)))
      ≤ ∑ m ∈ S, (((m.divisors.card : ℝ)^2 + ((M-m).divisors.card : ℝ)^2) / 2) := by
        apply Finset.sum_le_sum
        intro m hm
        nlinarith [sq_nonneg ((m.divisors.card : ℝ) - ((M-m).divisors.card : ℝ))]
    _ = ((∑ m ∈ S, (m.divisors.card : ℝ)^2) + (∑ m ∈ S, ((M-m).divisors.card : ℝ)^2)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ ((N : ℝ) * L^3 + 16 * (N : ℝ) * L^3) / 2 := by
        gcongr
    _ ≤ 12 * (N : ℝ) * L^3 := by
        have hNL : 0 ≤ (N : ℝ) * L^3 := by
          have hL0 : (0:ℝ) ≤ L := by
            rw [hL]
            have : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
            linarith
          exact mul_nonneg (by positivity) (pow_nonneg hL0 3)
        nlinarith

/-- `rConv11 N k = 0` when `N + k < 0` (empty convolution). -/
lemma rConv11_eq_zero_of_neg (N : ℕ) (k : ℤ) (hk : (N : ℤ) + k < 0) : rConv11 N k = 0 := by
  unfold rConv11
  have hM : ((N : ℤ) + k).toNat = 0 := Int.toNat_of_nonpos (le_of_lt hk)
  simp only [hM, Nat.zero_sub]
  apply Finset.sum_eq_zero
  intro m hm
  simp [vaughanLambda1_zero]

/-- `rConv11 N k = 0` when `N + k > 2N` (empty convolution: `m + (M−m) ≤ 2N`). -/
lemma rConv11_eq_zero_of_gt (N : ℕ) (k : ℤ) (hk : 2 * (N : ℤ) < (N : ℤ) + k) : rConv11 N k = 0 := by
  unfold rConv11
  apply Finset.sum_eq_zero
  intro m hm
  rw [Finset.mem_filter, Finset.mem_range] at hm
  have hnonneg : 0 ≤ (N : ℤ) + k := by omega
  have hM : (((N : ℤ) + k).toNat : ℤ) = (N : ℤ) + k := Int.toNat_of_nonneg hnonneg
  have hmN : m ≤ N := by omega
  have hpN : ((N : ℤ) + k).toNat - m ≤ N := hm.2
  omega

/-- Crude norm bound: `‖rConv11 N k‖ ≤ 12·(N+2)·L^5`, `L = 1+log(N+2)`. -/
lemma rConv11_norm_le (N : ℕ) (k : ℤ) :
    ‖rConv11 N k‖ ≤ 12 * ((N : ℝ) + 2) * (1 + Real.log ((N : ℝ) + 2)) ^ 5 := by
  set M := ((N : ℤ) + k).toNat with hM
  set L := 1 + Real.log ((N : ℝ) + 2) with hL
  have hL1 : 1 ≤ L := by
    rw [hL]
    have : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
    linarith
  have hL0 : (0:ℝ) ≤ L := by linarith
  by_cases hlt : (N : ℤ) + k < 0
  · rw [rConv11_eq_zero_of_neg N k hlt, norm_zero]
    have hpos : (0:ℝ) ≤ 12 * ((N : ℝ) + 2) * L^5 := by positivity
    linarith
  by_cases hgt : 2 * (N : ℤ) < (N : ℤ) + k
  · rw [rConv11_eq_zero_of_gt N k hgt, norm_zero]
    have hpos : (0:ℝ) ≤ 12 * ((N : ℝ) + 2) * L^5 := by positivity
    linarith
  have hMle : M ≤ 2 * N := by
    have hnonneg : 0 ≤ (N : ℤ) + k := by omega
    have hcast : (M : ℤ) = (N : ℤ) + k := by
      rw [hM]
      exact Int.toNat_of_nonneg hnonneg
    omega
  have hterm : ∀ m ∈ (Finset.range (N + 1)).filter (fun m => M - m ≤ N),
      ‖(vaughanLambda1 N m : ℂ) * (vaughanLambda1 N (M - m) : ℂ)‖
        ≤ L^2 * ((m.divisors.card : ℝ) * ((M-m).divisors.card : ℝ)) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨hmN, hMmN⟩ := hm
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |vaughanLambda1 N m| ≤ (m.divisors.card : ℝ) * L := by
      rw [hL]
      exact abs_vaughanLambda1_le_log N m (by omega)
    have h2 : |vaughanLambda1 N (M - m)| ≤ ((M-m).divisors.card : ℝ) * L := by
      rw [hL]
      exact abs_vaughanLambda1_le_log N (M - m) (by omega)
    calc |vaughanLambda1 N m| * |vaughanLambda1 N (M - m)|
        ≤ ((m.divisors.card : ℝ) * L) * (((M-m).divisors.card : ℝ) * L) := by
          apply mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = L^2 * ((m.divisors.card : ℝ) * ((M-m).divisors.card : ℝ)) := by ring
  calc ‖∑ m ∈ (Finset.range (N + 1)).filter (fun m => M - m ≤ N),
          (vaughanLambda1 N m : ℂ) * (vaughanLambda1 N (M - m) : ℂ)‖
      ≤ ∑ m ∈ (Finset.range (N + 1)).filter (fun m => M - m ≤ N),
          ‖(vaughanLambda1 N m : ℂ) * (vaughanLambda1 N (M - m) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ (Finset.range (N + 1)).filter (fun m => M - m ≤ N),
          L^2 * ((m.divisors.card : ℝ) * ((M-m).divisors.card : ℝ)) := Finset.sum_le_sum hterm
    _ = L^2 * ∑ m ∈ (Finset.range (N + 1)).filter (fun m => M - m ≤ N),
          ((m.divisors.card : ℝ) * ((M-m).divisors.card : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ L^2 * (12 * (N : ℝ) * L^3) := by
        apply mul_le_mul_of_nonneg_left (sum_tau_mul_tau_le N M hMle)
        exact pow_nonneg hL0 2
    _ = 12 * (N : ℝ) * L^5 := by ring
    _ ≤ 12 * ((N : ℝ) + 2) * L^5 := by
        have hL5 : 0 ≤ L^5 := pow_nonneg hL0 5
        have hNle : (N : ℝ) ≤ (N : ℝ) + 2 := by linarith
        nlinarith [hL5, hNle]

/-- The coefficient of `exp_sum_convolution` matches `rConv11`: `∑_m Λ₁(m)Λ₁(k−m) = r₁(k−N)`. -/
lemma rConv11_eq_sum (N k : ℕ) :
    (∑ m ∈ (Finset.range (N+1)).filter (fun m => m ≤ k ∧ k - m ≤ N),
      (vaughanLambda1 N m : ℂ) * (vaughanLambda1 N (k - m) : ℂ)) =
      rConv11 N ((k : ℤ) - (N : ℤ)) := by
  unfold rConv11
  rw [show ((N : ℤ) + ((k : ℤ) - (N : ℤ))).toNat = k from by
    rw [show ((N : ℤ) + ((k : ℤ) - (N : ℤ))) = (k : ℤ) from by ring]
    simp]
  have hphantom :
    (∑ m ∈ (Finset.range (N+1)).filter (fun m => k - m ≤ N),
        (vaughanLambda1 N m : ℂ) * (vaughanLambda1 N (k - m) : ℂ)) =
    (∑ m ∈ (Finset.range (N+1)).filter (fun m => k - m ≤ N ∧ m ≤ k),
        (vaughanLambda1 N m : ℂ) * (vaughanLambda1 N (k - m) : ℂ)) := by
    calc
      (∑ m ∈ (Finset.range (N+1)).filter (fun m => k - m ≤ N),
          (vaughanLambda1 N m : ℂ) * (vaughanLambda1 N (k - m) : ℂ)) =
        (∑ m ∈ (Finset.range (N+1)).filter (fun m => k - m ≤ N),
          (if m ≤ k then (vaughanLambda1 N m : ℂ) * (vaughanLambda1 N (k - m) : ℂ) else 0)) := by
            apply Finset.sum_congr rfl
            intro m hm
            by_cases hmk : m ≤ k
            · simp [hmk]
            · have hk0 : k - m = 0 := Nat.sub_eq_zero_of_le (by omega : k ≤ m)
              simp [hmk, hk0, vaughanLambda1_zero N]
      _ = (∑ m ∈ ((Finset.range (N+1)).filter (fun m => k - m ≤ N)).filter (fun m => m ≤ k),
          (vaughanLambda1 N m : ℂ) * (vaughanLambda1 N (k - m) : ℂ)) := by
            rw [← Finset.sum_filter]
      _ = (∑ m ∈ (Finset.range (N+1)).filter (fun m => k - m ≤ N ∧ m ≤ k),
          (vaughanLambda1 N m : ℂ) * (vaughanLambda1 N (k - m) : ℂ)) := by
            rw [Finset.filter_filter]
  rw [hphantom]
  refine Finset.sum_bij (fun m _ => k - m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
    refine ⟨?_, ?_⟩
    · exact Nat.lt_succ_of_le hm.2.2
    · refine ⟨?_, ?_⟩
      · rw [Nat.sub_sub_self hm.2.1]; exact Nat.le_of_lt_succ hm.1
      · omega
  · intro m₁ hm₁ m₂ hm₂ h
    simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    refine ⟨k - p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · exact Nat.lt_succ_of_le hp.2.1
      · refine ⟨?_, ?_⟩
        · omega
        · rw [Nat.sub_sub_self hp.2.2]; exact Nat.le_of_lt_succ hp.1
    · rw [Nat.sub_sub_self hp.2.2]
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    rw [Nat.sub_sub_self hm.2.1]
    ring

/-- The spectral representation of the (1,1) component: `F1²e(−Nα) = ∑_k r₁(k−N) e((k−N)α)`. -/
lemma C11_spectral_representation (N : ℕ) (α : ℝ) :
    F1 N α * F1 N α * e (-(N : ℝ) * α) =
      ∑ k ∈ Finset.range (2*N + 1),
        rConv11 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
  unfold F1
  rw [show e (-(N : ℝ) * α) = e (-((N : ℝ) * α)) from by congr 1; exact neg_mul (N : ℝ) α]
  rw [exp_sum_convolution N (fun m => (vaughanLambda1 N m : ℂ)) (fun n => (vaughanLambda1 N n : ℂ)) α]
  rw [Finset.sum_filter]
  simp_rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_filter]
  rw [← Finset.sum_mul]
  rw [rConv11_eq_sum N k]
  apply congr_arg (fun z : ℝ => rConv11 N ((k : ℤ) - (N : ℤ)) * e z)
  push_cast
  ring

/-- Lemma 16.2a, Step 2 (whole-circle integral): `∫₀¹ F₁² e(−Nα) dα = r₁(0) = Σ_{m+n=N} Λ₁(m)Λ₁(n)`
    (orthogonality of the exponential system `integral01_orthogonality`). -/
lemma integral_F1_sq_e_eq_rConv11 (N : ℕ) :
    integral01 (fun α => F1 N α * F1 N α * e (-(N : ℝ) * α)) = rConv11 N 0 := by
  unfold integral01
  have hpt : ∀ α : ℝ, F1 N α * F1 N α * e (-(N : ℝ) * α)
      = ∑ k ∈ Finset.range (2*N + 1),
          rConv11 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) :=
    fun α => C11_spectral_representation N α
  simp_rw [hpt]
  have hint : ∀ k ∈ Finset.range (2*N + 1), IntervalIntegrable
      (fun α : ℝ => rConv11 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α)) MeasureTheory.volume (0:ℝ) 1 := by
    intro k hk
    apply Continuous.intervalIntegrable
    unfold e
    fun_prop
  rw [intervalIntegral.integral_finsetSum hint]
  rw [Finset.sum_eq_single N]
  · -- the k = N term
    have hzero : ((N : ℤ) - (N : ℤ)) = 0 := by ring
    rw [hzero, intervalIntegral.integral_const_mul]
    rw [show (∫ x in (0:ℝ)..1, e ((((0:ℤ) : ℤ) : ℝ) * x)) = 1 from by
      have := integral01_orthogonality 0
      simpa [integral01] using this]
    simp
  · -- k ≠ N terms vanish
    intro k hk hkne
    rw [intervalIntegral.integral_const_mul]
    have hne : ((k : ℤ) - (N : ℤ)) ≠ 0 := by
      intro h
      exact hkne (by omega)
    rw [show (∫ x in (0:ℝ)..1, e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * x)) = 0 from by
      have := integral01_orthogonality ((k : ℤ) - (N : ℤ))
      simp [integral01, hne] at this ⊢
      exact this]
    simp
  · -- N is in the range
    intro hN
    rw [Finset.mem_range] at hN
    omega

/-- The spectral form of `C_m^{(1,1)}`: `∫_𝔪 F₁² e(−Nα) = Σ_k r₁(k−N) ∫_𝔪 e((k−N)α)` (Lemma 16.2a, Step 1). -/
lemma C11_minorArcIntegral_spectral (N : ℕ) :
    CminComp (majorArcs N) N 1 1 =
      ∑ k ∈ Finset.range (2*N + 1),
        rConv11 N ((k : ℤ) - (N : ℤ)) * (minorArcIntegral (majorArcs N) (fun α => e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α))) := by
  unfold CminComp vaughanF_component
  simp only [if_true]
  rw [show (fun α => F1 N α * F1 N α * e (-(N : ℝ) * α)) = (fun α => ∑ k ∈ Finset.range (2*N + 1), rConv11 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α)) from by
    funext α
    exact C11_spectral_representation N α]
  unfold minorArcIntegral
  rw [MeasureTheory.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [MeasureTheory.integral_const_mul]
  · intro k hk
    have hcont : Continuous (fun α : ℝ => rConv11 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α)) := by
      unfold e
      fun_prop
    exact (hcont.integrableOn_Icc : MeasureTheory.IntegrableOn (fun α : ℝ => rConv11 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α)) (Set.Icc (0 : ℝ) 1) MeasureTheory.volume).mono (Set.diff_subset) le_rfl

/-- `C_m^{(1,1)}` in terms of the complex Fourier coefficients: `∑_k r₁(k−N)·κ(k)`
    (immediate corollary of `C11_minorArcIntegral_spectral` and `kappaComplex`). -/
lemma C11_spectral_kappa (N : ℕ) :
    CminComp (majorArcs N) N 1 1 =
      ∑ k ∈ Finset.range (2 * N + 1),
        rConv11 N ((k : ℤ) - (N : ℤ)) * kappaComplex N ((k : ℤ) - (N : ℤ)) := by
  rw [C11_minorArcIntegral_spectral]
  exact Finset.sum_congr rfl (fun k _ => by
    simp only [kappaComplex, minorArcIntegral, minorArcs, Set.Icc])

/-! ## Spectral form for `C_m^{(3,3)}` (input to the §20.5 `hFive` interface) -/

/-- The (3,3) convolution coefficient `r₃(k) = ∑_{m+n=N+k, m,n≤N} Λ₃(m)Λ₃(n)`. -/
def rConv33 (N : ℕ) (k : ℤ) : ℂ :=
  ∑ m ∈ (Finset.range (N + 1)).filter (fun m => ((N : ℤ) + k).toNat - m ≤ N),
    (vaughanLambda3 N m : ℂ) * (vaughanLambda3 N (((N : ℤ) + k).toNat - m) : ℂ)

/-- Coefficient match for `rConv33` against `exp_sum_convolution`. -/
lemma rConv33_eq_sum (N k : ℕ) :
    (∑ m ∈ (Finset.range (N + 1)).filter (fun m => m ≤ k ∧ k - m ≤ N),
      (vaughanLambda3 N m : ℂ) * (vaughanLambda3 N (k - m) : ℂ)) =
      rConv33 N ((k : ℤ) - (N : ℤ)) := by
  unfold rConv33
  rw [show ((N : ℤ) + ((k : ℤ) - (N : ℤ))).toNat = k from by
    rw [show ((N : ℤ) + ((k : ℤ) - (N : ℤ))) = (k : ℤ) from by ring]
    simp]
  have hphantom :
    (∑ m ∈ (Finset.range (N + 1)).filter (fun m => k - m ≤ N),
        (vaughanLambda3 N m : ℂ) * (vaughanLambda3 N (k - m) : ℂ)) =
    (∑ m ∈ (Finset.range (N + 1)).filter (fun m => k - m ≤ N ∧ m ≤ k),
        (vaughanLambda3 N m : ℂ) * (vaughanLambda3 N (k - m) : ℂ)) := by
    calc
      (∑ m ∈ (Finset.range (N + 1)).filter (fun m => k - m ≤ N),
          (vaughanLambda3 N m : ℂ) * (vaughanLambda3 N (k - m) : ℂ)) =
        (∑ m ∈ (Finset.range (N + 1)).filter (fun m => k - m ≤ N),
          (if m ≤ k then (vaughanLambda3 N m : ℂ) * (vaughanLambda3 N (k - m) : ℂ) else 0)) := by
            apply Finset.sum_congr rfl
            intro m hm
            by_cases hmk : m ≤ k
            · simp [hmk]
            · have hk0 : k - m = 0 := Nat.sub_eq_zero_of_le (by omega : k ≤ m)
              simp [hmk, hk0, vaughanLambda3_zero N]
      _ = (∑ m ∈ ((Finset.range (N + 1)).filter (fun m => k - m ≤ N)).filter (fun m => m ≤ k),
          (vaughanLambda3 N m : ℂ) * (vaughanLambda3 N (k - m) : ℂ)) := by
            rw [← Finset.sum_filter]
      _ = (∑ m ∈ (Finset.range (N + 1)).filter (fun m => k - m ≤ N ∧ m ≤ k),
          (vaughanLambda3 N m : ℂ) * (vaughanLambda3 N (k - m) : ℂ)) := by
            rw [Finset.filter_filter]
  rw [hphantom]
  refine Finset.sum_bij (fun m _ => k - m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
    refine ⟨?_, ?_⟩
    · exact Nat.lt_succ_of_le hm.2.2
    · refine ⟨?_, ?_⟩
      · rw [Nat.sub_sub_self hm.2.1]; exact Nat.le_of_lt_succ hm.1
      · omega
  · intro m₁ hm₁ m₂ hm₂ h
    simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    refine ⟨k - p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · exact Nat.lt_succ_of_le hp.2.1
      · refine ⟨?_, ?_⟩
        · omega
        · rw [Nat.sub_sub_self hp.2.2]; exact Nat.le_of_lt_succ hp.1
    · rw [Nat.sub_sub_self hp.2.2]
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    rw [Nat.sub_sub_self hm.2.1]
    ring

/-- Spectral reindexing: `F3²e(−Nα) = Σ_k r₃(k−N) e((k−N)α)`. -/
lemma C33_spectral_representation (N : ℕ) (α : ℝ) :
    F3 N α * F3 N α * e (-(N : ℝ) * α) =
      ∑ k ∈ Finset.range (2 * N + 1),
        rConv33 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
  unfold F3
  rw [show e (-(N : ℝ) * α) = e (-((N : ℝ) * α)) from by congr 1; exact neg_mul (N : ℝ) α]
  rw [exp_sum_convolution N (fun m => (vaughanLambda3 N m : ℂ)) (fun n => (vaughanLambda3 N n : ℂ)) α]
  rw [Finset.sum_filter]
  simp_rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_filter]
  rw [← Finset.sum_mul]
  rw [rConv33_eq_sum N k]
  apply congr_arg (fun z : ℝ => rConv33 N ((k : ℤ) - (N : ℤ)) * e z)
  push_cast
  ring

/-- Spectral form: `C_m^{(3,3)} = Σ_k r₃(k−N)·κ(k)`. -/
lemma C33_spectral_kappa (N : ℕ) :
    CminComp (majorArcs N) N 3 3 =
      ∑ k ∈ Finset.range (2 * N + 1),
        rConv33 N ((k : ℤ) - (N : ℤ)) * kappaComplex N ((k : ℤ) - (N : ℤ)) := by
  change minorArcIntegral (majorArcs N)
      (fun α => F3 N α * F3 N α * e (-(N : ℝ) * α)) = _
  have hpt : ∀ α, F3 N α * F3 N α * e (-(N : ℝ) * α) =
      ∑ k ∈ Finset.range (2 * N + 1),
        rConv33 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) :=
    fun α => C33_spectral_representation N α
  simp_rw [hpt]
  rw [minorArcIntegral_finset_sum (majorArcs N) (Finset.range (2 * N + 1))
    (fun k => rConv33 N ((k : ℤ) - (N : ℤ))) (fun k => (((k : ℤ) - (N : ℤ) : ℤ) : ℝ))]
  exact Finset.sum_congr rfl (fun k _ => by
    simp only [kappaComplex, minorArcIntegral, minorArcs, Set.Icc])

/-! ## Spectral form for `C_m^{(1,3)}` (input to Prop 21.6 / `C13_bound`) -/

/-- The (1,3) convolution coefficient `r₁₃(k) = ∑_{m+n=N+k, m,n≤N} Λ₁(m)Λ₃(n)`. -/
def rConv13 (N : ℕ) (k : ℤ) : ℂ :=
  ∑ m ∈ (Finset.range (N + 1)).filter (fun m => ((N : ℤ) + k).toNat - m ≤ N),
    (vaughanLambda1 N m : ℂ) * (vaughanLambda3 N (((N : ℤ) + k).toNat - m) : ℂ)

/-- Coefficient match for `rConv13` against `exp_sum_convolution`. -/
lemma rConv13_eq_sum (N k : ℕ) :
    (∑ m ∈ (Finset.range (N + 1)).filter (fun m => m ≤ k ∧ k - m ≤ N),
      (vaughanLambda1 N m : ℂ) * (vaughanLambda3 N (k - m) : ℂ)) =
      rConv13 N ((k : ℤ) - (N : ℤ)) := by
  unfold rConv13
  rw [show ((N : ℤ) + ((k : ℤ) - (N : ℤ))).toNat = k from by
    rw [show ((N : ℤ) + ((k : ℤ) - (N : ℤ))) = (k : ℤ) from by ring]
    simp]
  -- Asymmetric convolution: equate filters without the symmetric reindex bijection.
  have hphantom :
    (∑ m ∈ (Finset.range (N + 1)).filter (fun m => k - m ≤ N),
        (vaughanLambda1 N m : ℂ) * (vaughanLambda3 N (k - m) : ℂ)) =
    (∑ m ∈ (Finset.range (N + 1)).filter (fun m => k - m ≤ N ∧ m ≤ k),
        (vaughanLambda1 N m : ℂ) * (vaughanLambda3 N (k - m) : ℂ)) := by
    calc
      (∑ m ∈ (Finset.range (N + 1)).filter (fun m => k - m ≤ N),
          (vaughanLambda1 N m : ℂ) * (vaughanLambda3 N (k - m) : ℂ)) =
        (∑ m ∈ (Finset.range (N + 1)).filter (fun m => k - m ≤ N),
          (if m ≤ k then (vaughanLambda1 N m : ℂ) * (vaughanLambda3 N (k - m) : ℂ) else 0)) := by
            apply Finset.sum_congr rfl
            intro m hm
            by_cases hmk : m ≤ k
            · simp [hmk]
            · have hk0 : k - m = 0 := Nat.sub_eq_zero_of_le (by omega : k ≤ m)
              simp [hmk, hk0, vaughanLambda3_zero N]
      _ = (∑ m ∈ ((Finset.range (N + 1)).filter (fun m => k - m ≤ N)).filter (fun m => m ≤ k),
          (vaughanLambda1 N m : ℂ) * (vaughanLambda3 N (k - m) : ℂ)) := by
            rw [← Finset.sum_filter]
      _ = (∑ m ∈ (Finset.range (N + 1)).filter (fun m => k - m ≤ N ∧ m ≤ k),
          (vaughanLambda1 N m : ℂ) * (vaughanLambda3 N (k - m) : ℂ)) := by
            rw [Finset.filter_filter]
  rw [hphantom]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Spectral reindexing: `F1·F3·e(−Nα) = Σ_k r₁₃(k−N) e((k−N)α)`. -/
lemma C13_spectral_representation (N : ℕ) (α : ℝ) :
    F1 N α * F3 N α * e (-(N : ℝ) * α) =
      ∑ k ∈ Finset.range (2 * N + 1),
        rConv13 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
  unfold F1 F3
  rw [show e (-(N : ℝ) * α) = e (-((N : ℝ) * α)) from by congr 1; exact neg_mul (N : ℝ) α]
  rw [exp_sum_convolution N (fun m => (vaughanLambda1 N m : ℂ)) (fun n => (vaughanLambda3 N n : ℂ)) α]
  rw [Finset.sum_filter]
  simp_rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_filter]
  rw [← Finset.sum_mul]
  rw [rConv13_eq_sum N k]
  apply congr_arg (fun z : ℝ => rConv13 N ((k : ℤ) - (N : ℤ)) * e z)
  push_cast
  ring

/-- Spectral form: `C_m^{(1,3)} = Σ_k r₁₃(k−N)·κ(k)`. -/
lemma C13_spectral_kappa (N : ℕ) :
    CminComp (majorArcs N) N 1 3 =
      ∑ k ∈ Finset.range (2 * N + 1),
        rConv13 N ((k : ℤ) - (N : ℤ)) * kappaComplex N ((k : ℤ) - (N : ℤ)) := by
  change minorArcIntegral (majorArcs N)
      (fun α => F1 N α * F3 N α * e (-(N : ℝ) * α)) = _
  have hpt : ∀ α, F1 N α * F3 N α * e (-(N : ℝ) * α) =
      ∑ k ∈ Finset.range (2 * N + 1),
        rConv13 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) :=
    fun α => C13_spectral_representation N α
  simp_rw [hpt]
  rw [minorArcIntegral_finset_sum (majorArcs N) (Finset.range (2 * N + 1))
    (fun k => rConv13 N ((k : ℤ) - (N : ℤ))) (fun k => (((k : ℤ) - (N : ℤ) : ℤ) : ℝ))]
  exact Finset.sum_congr rfl (fun k _ => by
    simp only [kappaComplex, minorArcIntegral, minorArcs, Set.Icc])

/-! ## Bridge: real part of kappaComplex = kappa -/

/-- `rConv11 N k` is real (Λ₁ is real-valued) -/
lemma rConv11_im_zero (N : ℕ) (k : ℤ) : (rConv11 N k).im = 0 := by
  unfold rConv11
  simp only [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro m hm
  simp

/-- `rConv11 N k` equals its realization -/
lemma rConv11_eq_ofReal_re (N : ℕ) (k : ℤ) : rConv11 N k = ((rConv11 N k).re : ℂ) := by
  have h := rConv11_im_zero N k
  apply Complex.ext
  · simp
  · simp [h]


/-! ## Explicit real sum form of rConv11 -/

/-- Explicit sum for `Re(rConv11 N (k−N))` -/
lemma rConv11_re_eq_sum (N k : ℕ) :
    (rConv11 N ((k : ℤ) - (N : ℤ))).re =
      ∑ m ∈ (Finset.range (N+1)).filter (fun m => m ≤ k ∧ k - m ≤ N),
        vaughanLambda1 N m * vaughanLambda1 N (k - m) := by
  have h := rConv11_eq_sum N k
  have h2 := congrArg Complex.re h
  have h3 : ∀ i : ℕ, ((vaughanLambda1 N i : ℂ) * (vaughanLambda1 N (k - i) : ℂ)).re
      = vaughanLambda1 N i * vaughanLambda1 N (k - i) := fun i => by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [Complex.re_sum, h3] at h2
  exact h2.symm

/-! ## C11 with real rConv11 coefficients -/

/-- Real-coefficient form of `C11` (c_k = Re rConv11) -/
lemma C11_eq_real_sum (N : ℕ) :
    CminComp (majorArcs N) N 1 1 =
      ∑ k ∈ Finset.range (2*N+1),
        kappaComplex N ((k:ℤ) - (N:ℤ)) * ((rConv11 N ((k:ℤ) - (N:ℤ))).re : ℂ) := by
  rw [C11_spectral_kappa]
  apply Finset.sum_congr rfl
  intro k hk
  rw [rConv11_eq_ofReal_re]; simp
  ring


/-! ## Abel summation form of C11 -/

/-- **Abel decomposition form of C11** -/
lemma C11_abel_form (N : ℕ) :
    CminComp (majorArcs N) N 1 1 =
      kappaComplex N ((2*N:ℤ) - (N:ℤ)) *
        (∑ k ∈ Finset.range (2*N+1), ((rConv11 N ((k:ℤ)-(N:ℤ))).re : ℂ))
      - ∑ k ∈ Finset.range (2*N),
          (kappaComplex N (((k+1:ℕ):ℤ)-(N:ℤ)) - kappaComplex N ((k:ℤ)-(N:ℤ))) *
          (∑ j ∈ Finset.range (k+1), ((rConv11 N ((j:ℤ)-(N:ℤ))).re : ℂ)) := by
  rw [C11_eq_real_sum]
  exact Finset.sum_range_by_parts (fun k => kappaComplex N ((k:ℤ)-(N:ℤ))) (fun k => ((rConv11 N ((k:ℤ)-(N:ℤ))).re : ℂ)) (2*N+1)

/-! ## |kappaComplex| <= 1 -/

/-- Convolution integral with two frequency scalings: `∫₀¹ (Σ a_m e(d₁mα))(Σ b_n e(d₂nα))e(−Nα) = Σ_{d₁m+d₂n=N} a_m b_n` -/
lemma integral01_scaled_two (N d₁ d₂ : ℕ) (a b : ℕ → ℂ) :
    integral01 (fun α => (∑ m ∈ Finset.range (N/d₁+1), a m * e (α * ((d₁*m:ℕ):ℝ))) *
                          (∑ n ∈ Finset.range (N/d₂+1), b n * e (α * ((d₂*n:ℕ):ℝ))) *
                          e (-(N:ℝ)*α))
      = ∑ m ∈ Finset.range (N/d₁+1), ∑ n ∈ Finset.range (N/d₂+1),
          (if d₁*m + d₂*n = N then a m * b n else 0) := by
  let s₁ := Finset.range (N/d₁+1)
  let s₂ := Finset.range (N/d₂+1)
  have hfun : (fun α => (∑ m ∈ s₁, a m * e (α * ((d₁*m:ℕ):ℝ))) *
                          (∑ n ∈ s₂, b n * e (α * ((d₂*n:ℕ):ℝ))) *
                          e (-(N:ℝ)*α))
      = (fun α => ∑ m ∈ s₁, ∑ n ∈ s₂,
          a m * b n * e ((↑(((d₁*m + d₂*n : ℕ) : ℤ) - (N:ℤ)) : ℝ) * α)) := by
    funext α
    calc (∑ m ∈ s₁, a m * e (α * ((d₁*m:ℕ):ℝ))) * (∑ n ∈ s₂, b n * e (α * ((d₂*n:ℕ):ℝ))) * e (-(N:ℝ)*α)
        = (∑ m ∈ s₁, ∑ n ∈ s₂, (a m * e (α * ((d₁*m:ℕ):ℝ))) * (b n * e (α * ((d₂*n:ℕ):ℝ)))) * e (-(N:ℝ)*α) := by
            rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      _ = ∑ m ∈ s₁, (∑ n ∈ s₂, (a m * e (α * ((d₁*m:ℕ):ℝ))) * (b n * e (α * ((d₂*n:ℕ):ℝ)))) * e (-(N:ℝ)*α) := by
            rw [Finset.sum_mul]
      _ = ∑ m ∈ s₁, ∑ n ∈ s₂, a m * b n * e ((↑(((d₁*m + d₂*n : ℕ) : ℤ) - (N:ℤ)) : ℝ) * α) := by
            apply Finset.sum_congr rfl; intro m hm
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro n hn
            calc (a m * e (α * ((d₁*m:ℕ):ℝ))) * (b n * e (α * ((d₂*n:ℕ):ℝ))) * e (-(N:ℝ)*α)
                = a m * b n * (e (α * ((d₁*m:ℕ):ℝ)) * e (α * ((d₂*n:ℕ):ℝ)) * e (-(N:ℝ)*α)) := by ring_nf
              _ = a m * b n * e ((↑(((d₁*m + d₂*n : ℕ) : ℤ) - (N:ℤ)) : ℝ) * α) := by
                  rw [e_add, e_add]
                  congr 1
                  push_cast
                  ring
  rw [hfun]
  rw [integral01_sum s₁ _ (fun m hm => intervalIntegrable_sum_mul s₂ (fun n => a m * b n) (fun n => ((↑(((d₁*m + d₂*n : ℕ) : ℤ) - (N:ℤ)) : ℝ))))]
  apply Finset.sum_congr rfl
  intro m hm
  rw [integral01_sum s₂ (fun n α => a m * b n * e ((↑(((d₁*m + d₂*n : ℕ) : ℤ) - (N:ℤ)) : ℝ) * α))
    (fun n hn => (continuous_const.mul (continuous_e_term ((↑(((d₁*m + d₂*n : ℕ) : ℤ) - (N:ℤ)) : ℝ)))).intervalIntegrable 0 1)]
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral01_smul, integral01_orthogonality]
  have hkiff : ((((d₁*m + d₂*n : ℕ) : ℤ) - (N:ℤ)) = 0) ↔ d₁*m + d₂*n = N := by
    constructor
    · intro h
      have h2 : ((d₁*m + d₂*n : ℕ) : ℤ) = (N:ℤ) := sub_eq_zero.mp h
      exact_mod_cast h2
    · intro h; rw [h]; simp
  by_cases hkN : d₁*m + d₂*n = N
  · rw [if_pos (hkiff.mpr hkN), if_pos hkN, mul_one]
  · rw [if_neg (fun h => hkN (hkiff.mp h)), if_neg hkN, mul_zero]


/-! ## v as Fourier transform of interval indicator (Plancherel route) -/

open scoped RealInnerProductSpace FourierTransform in
set_option maxHeartbeats 800000 in
/-- `v N β` is the Fourier transform of the indicator function of `[0,N]` (evaluated at `−β`) -/
lemma v_eq_fourier_indicator (N : ℕ) (β : ℝ) :
    v N β = 𝓕 (fun t : ℝ => (Set.Icc (0:ℝ) (N:ℝ)).indicator (fun _ => (1:ℂ)) t) (-β) := by
  rw [Real.fourier_eq']
  simp only [RCLike.inner_apply]
  simp_rw [show ∀ x : ℝ, (starRingEnd ℝ) x = x from fun x => by simp]
  have hfun : (fun x : ℝ => Complex.exp ((↑(-2 * Real.pi * ((-β) * x)) * Complex.I))
        • ((Set.Icc (0:ℝ) (N:ℝ)).indicator (fun _ => (1:ℂ)) x))
      = (fun x : ℝ => (Set.Icc (0:ℝ) (N:ℝ)).indicator (fun t => e (t * β)) x) := by
    funext x
    by_cases hx : x ∈ Set.Icc (0:ℝ) (N:ℝ)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_eq_mul, mul_one]
      unfold e
      congr 1
      push_cast
      ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
  rw [hfun]
  beta_reduce
  rw [MeasureTheory.integral_indicator (measurableSet_Icc (a := (0:ℝ)) (b := (N:ℝ)))]
  beta_reduce
  unfold v
  rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ (N:ℝ))]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  beta_reduce
  rw [mul_comm]


/-! ## Triangle function for the Plancherel route -/

open scoped RealInnerProductSpace FourierTransform in
/-- Triangle function `tri_N(t) = max 0 (N − |t|)` -/
noncomputable def tri (N : ℕ) (t : ℝ) : ℂ := ((max 0 ((N:ℝ) - |t|) : ℝ) : ℂ)

lemma continuous_tri (N : ℕ) : Continuous (tri N) := by
  unfold tri
  fun_prop

lemma hasCompactSupport_tri (N : ℕ) : HasCompactSupport (tri N) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℝ) (N:ℝ))
  intro t ht
  unfold tri
  simp only [Complex.ofReal_eq_zero]
  have h1 : (N:ℝ) < |t| := by
    have h2 : ¬ (dist t 0 ≤ (N:ℝ)) := ht
    rw [dist_zero_right, Real.norm_eq_abs] at h2
    exact not_le.mp h2
  have h2 : (N:ℝ) - |t| < 0 := by linarith
  rw [max_eq_left (le_of_lt h2)]

lemma integrable_tri (N : ℕ) : MeasureTheory.Integrable (tri N) :=
  (continuous_tri N).integrable_of_hasCompactSupport (hasCompactSupport_tri N)

/-- `tri_N(0) = N` -/
lemma tri_zero (N : ℕ) : tri N 0 = (N : ℂ) := by
  unfold tri
  simp

/-! ## Step A.2: Type I expansion of the whole-circle F1^2 integral -/

lemma cont_e_mul_scaled (c : ℂ) (d m : ℕ) :
    Continuous (fun α : ℝ => c * e (α * ((d*m:ℕ):ℝ))) := by
  have h : Continuous (fun α : ℝ => c * e (((d*m:ℕ):ℝ) * α)) :=
    continuous_const.mul (continuous_e_term _)
  refine h.congr (fun α => ?_)
  simp only [mul_comm]

set_option maxHeartbeats 3000000 in
lemma integral01_F1_sq_typeI (N : ℕ) :
    integral01 (fun α => F1 N α * F1 N α * e (-(N:ℝ)*α))
      = ∑ d ∈ (Finset.range (N+1)).filter (fun d : ℕ => 0 < d ∧ (d:ℝ) ≤ vaughanU N),
          ∑ d₂ ∈ (Finset.range (N+1)).filter (fun d₂ : ℕ => 0 < d₂ ∧ (d₂:ℝ) ≤ vaughanU N),
            (moebius d : ℂ) * (moebius d₂ : ℂ) *
              (∑ m ∈ Finset.range (N/d+1), ∑ n ∈ Finset.range (N/d₂+1),
                (if d*m + d₂*n = N then (Real.log (m:ℝ) : ℂ) * (Real.log (n:ℝ) : ℂ) else 0)) := by
  set Φ : ℕ → ℝ → ℂ := fun d α => ∑ m ∈ Finset.range (N/d+1), (Real.log (m:ℝ) : ℂ) * e (α * ((d*m:ℕ):ℝ)) with hΦdef
  have hA : ∀ α, F1 N α = ∑ d ∈ (Finset.range (N+1)).filter (fun d : ℕ => 0 < d ∧ (d:ℝ) ≤ vaughanU N),
      (moebius d : ℂ) * Φ d α := by
    intro α
    rw [F1_moebius_expansion]
    apply Finset.sum_congr rfl; intro d hd
    congr 1
    simp only [hΦdef]
    apply Finset.sum_congr rfl; intro m hm
    congr 1
    push_cast
    ring
  have hΦ : ∀ d : ℕ, Continuous (Φ d) := by
    intro d
    simp only [hΦdef]
    exact continuous_finset_sum _ (fun m hm => cont_e_mul_scaled _ d m)
  have hΦc : ∀ d : ℕ, Continuous (fun α : ℝ => (moebius d : ℂ) * Φ d α) :=
    fun d => continuous_const.mul (hΦ d)
  have hΦcc : ∀ d d₂ : ℕ, Continuous (fun α : ℝ => ((moebius d : ℂ) * Φ d α) * ((moebius d₂ : ℂ) * Φ d₂ α) * e (-(N:ℝ)*α)) := by
    intro d d₂
    exact Continuous.mul (Continuous.mul (hΦc d) (hΦc d₂)) (continuous_e_term (-(N:ℝ)))
  rw [show (fun α => F1 N α * F1 N α * e (-(N:ℝ)*α))
      = (fun α => (∑ d ∈ (Finset.range (N+1)).filter (fun d : ℕ => 0 < d ∧ (d:ℝ) ≤ vaughanU N), (moebius d : ℂ) * Φ d α) *
          (∑ d₂ ∈ (Finset.range (N+1)).filter (fun d₂ : ℕ => 0 < d₂ ∧ (d₂:ℝ) ≤ vaughanU N), (moebius d₂ : ℂ) * Φ d₂ α) *
          e (-(N:ℝ)*α)) from by funext α; rw [hA α]]
  calc integral01 (fun α => (∑ d ∈ (Finset.range (N+1)).filter (fun d : ℕ => 0 < d ∧ (d:ℝ) ≤ vaughanU N), (moebius d : ℂ) * Φ d α) *
          (∑ d₂ ∈ (Finset.range (N+1)).filter (fun d₂ : ℕ => 0 < d₂ ∧ (d₂:ℝ) ≤ vaughanU N), (moebius d₂ : ℂ) * Φ d₂ α) *
          e (-(N:ℝ)*α))
      = integral01 (fun α => ∑ d ∈ (Finset.range (N+1)).filter (fun d : ℕ => 0 < d ∧ (d:ℝ) ≤ vaughanU N),
          ((moebius d : ℂ) * Φ d α) *
          (∑ d₂ ∈ (Finset.range (N+1)).filter (fun d₂ : ℕ => 0 < d₂ ∧ (d₂:ℝ) ≤ vaughanU N), (moebius d₂ : ℂ) * Φ d₂ α) *
          e (-(N:ℝ)*α)) := by
        unfold integral01
        apply intervalIntegral.integral_congr; intro α _
        beta_reduce
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ d ∈ (Finset.range (N+1)).filter (fun d : ℕ => 0 < d ∧ (d:ℝ) ≤ vaughanU N),
          integral01 (fun α => ((moebius d : ℂ) * Φ d α) *
          (∑ d₂ ∈ (Finset.range (N+1)).filter (fun d₂ : ℕ => 0 < d₂ ∧ (d₂:ℝ) ≤ vaughanU N), (moebius d₂ : ℂ) * Φ d₂ α) *
          e (-(N:ℝ)*α)) := by
        rw [integral01_sum _ _ (fun d hd => by
          apply Continuous.intervalIntegrable
          exact Continuous.mul (Continuous.mul (hΦc d) (continuous_finset_sum _ (fun d₂ hd₂ => hΦc d₂))) (continuous_e_term (-(N:ℝ))))]
    _ = ∑ d ∈ (Finset.range (N+1)).filter (fun d : ℕ => 0 < d ∧ (d:ℝ) ≤ vaughanU N),
          ∑ d₂ ∈ (Finset.range (N+1)).filter (fun d₂ : ℕ => 0 < d₂ ∧ (d₂:ℝ) ≤ vaughanU N),
          integral01 (fun α => ((moebius d : ℂ) * Φ d α) * ((moebius d₂ : ℂ) * Φ d₂ α) * e (-(N:ℝ)*α)) := by
        apply Finset.sum_congr rfl; intro d hd
        rw [show integral01 (fun α => ((moebius d : ℂ) * Φ d α) *
            (∑ d₂ ∈ (Finset.range (N+1)).filter (fun d₂ : ℕ => 0 < d₂ ∧ (d₂:ℝ) ≤ vaughanU N), (moebius d₂ : ℂ) * Φ d₂ α) *
            e (-(N:ℝ)*α))
          = integral01 (fun α => ∑ d₂ ∈ (Finset.range (N+1)).filter (fun d₂ : ℕ => 0 < d₂ ∧ (d₂:ℝ) ≤ vaughanU N),
              ((moebius d : ℂ) * Φ d α) * ((moebius d₂ : ℂ) * Φ d₂ α) * e (-(N:ℝ)*α)) from by
            unfold integral01
            apply intervalIntegral.integral_congr; intro α _
            beta_reduce
            rw [Finset.mul_sum, Finset.sum_mul]]
        rw [integral01_sum _ _ (fun d₂ hd₂ => by
          apply Continuous.intervalIntegrable
          exact hΦcc d d₂)]
    _ = ∑ d ∈ (Finset.range (N+1)).filter (fun d : ℕ => 0 < d ∧ (d:ℝ) ≤ vaughanU N),
          ∑ d₂ ∈ (Finset.range (N+1)).filter (fun d₂ : ℕ => 0 < d₂ ∧ (d₂:ℝ) ≤ vaughanU N),
            (moebius d : ℂ) * (moebius d₂ : ℂ) *
              (∑ m ∈ Finset.range (N/d+1), ∑ n ∈ Finset.range (N/d₂+1),
                (if d*m + d₂*n = N then (Real.log (m:ℝ) : ℂ) * (Real.log (n:ℝ) : ℂ) else 0)) := by
        apply Finset.sum_congr rfl; intro d hd
        apply Finset.sum_congr rfl; intro d₂ hd₂
        rw [show integral01 (fun α => ((moebius d : ℂ) * Φ d α) * ((moebius d₂ : ℂ) * Φ d₂ α) * e (-(N:ℝ)*α))
          = integral01 (fun α => ((moebius d : ℂ) * (moebius d₂ : ℂ)) * (Φ d α * Φ d₂ α * e (-(N:ℝ)*α))) from by
            unfold integral01
            apply intervalIntegral.integral_congr; intro α _
            beta_reduce
            ring]
        rw [integral01_smul]
        congr 1
        simp only [hΦdef]
        exact integral01_scaled_two N d d₂ (fun m => (Real.log (m:ℝ) : ℂ)) (fun n => (Real.log (n:ℝ) : ℂ))


/-! ## Lemma 16.2a: whole-circle minus major-arc decomposition -/

/-- **Step 1**: arithmetic expansion of `F₁²` over the whole circle (original L2042) -/
lemma integral01_F1_sq (N : ℕ) :
    integral01 (fun α => F1 N α * F1 N α * e (-(N : ℝ) * α))
      = ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
          (if m + n = N then (vaughanLambda1 N m : ℂ) * (vaughanLambda1 N n : ℂ) else 0) := by
  unfold F1
  exact convolution_integral_two N (fun n => (vaughanLambda1 N n : ℂ)) (fun n => (vaughanLambda1 N n : ℂ))

/-- **Step 2**: `C^(1,1)_m = (whole circle) − (major arcs)` (original: "subtracting the two") -/
lemma CminComp_11_decomp (N : ℕ) :
    CminComp (majorArcs N) N 1 1
      = integral01 (fun α => F1 N α * F1 N α * e (-(N : ℝ) * α))
        - ∫ α in majorArcs N, F1 N α * F1 N α * e (-(N : ℝ) * α) := by
  have hf : MeasureTheory.IntegrableOn (fun α : ℝ => F1 N α * F1 N α * e (-(N : ℝ) * α))
      (Set.Icc (0 : ℝ) 1) := by
    apply Continuous.integrableOn_Icc
    unfold F1 e
    fun_prop
  have hmaj : MeasurableSet (majorArcs N) := measurableSet_majorArcs N
  have hsub : majorArcs N ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.1⟩
  unfold CminComp minorArcIntegral
  rw [show vaughanF_component 1 N = F1 N from by
    funext α; unfold vaughanF_component; simp]
  rw [show (∫ x in (Set.Icc (0 : ℝ) 1) \ majorArcs N, F1 N x * F1 N x * e (-(N : ℝ) * x))
      = (∫ x in Set.Icc (0 : ℝ) 1, F1 N x * F1 N x * e (-(N : ℝ) * x))
        - (∫ x in majorArcs N, F1 N x * F1 N x * e (-(N : ℝ) * x)) from by
    rw [MeasureTheory.setIntegral_sdiff hmaj hf hsub]]
  rw [← integral01_eq_setIntegral]


/-- Additive-convolution reindexing (finite): `∑_{M≤K} ∑_{m≤M} a_m b_{M−m} = ∑_{m≤K} ∑_{n≤K−m} a_m b_n`.
    This is the combinatorial core of Theorem 16.4: the change of variables `(M,m) ↦ (m,M−m)`. -/
lemma sum_convolution_reindex (K : ℕ) (a b : ℕ → ℂ) :
    (∑ M ∈ Finset.range (K + 1), (∑ m ∈ Finset.range (M + 1), a m * b (M - m))) =
      ∑ m ∈ Finset.range (K + 1), ∑ n ∈ Finset.range (K - m + 1), a m * b n := by
  rw [← Finset.sum_sigma (s := Finset.range (K + 1)) (t := fun M => Finset.range (M + 1))
      (f := fun x => a x.2 * b (x.1 - x.2))]
  rw [← Finset.sum_sigma (s := Finset.range (K + 1)) (t := fun m => Finset.range (K - m + 1))
      (f := fun x => a x.1 * b x.2)]
  refine Finset.sum_bij (fun x _ => Sigma.mk x.2 (x.1 - x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    constructor <;> omega
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [Sigma.mk.injEq] at h
    have hM : x₁.1 = x₂.1 := by
      have hm₁ : x₁.2 ≤ x₁.1 := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sigma.mp hx₁).2)
      have hm₂ : x₂.2 ≤ x₂.1 := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sigma.mp hx₂).2)
      have hm : x₁.2 = x₂.2 := h.1
      have hs : x₁.1 - x₁.2 = x₂.1 - x₂.2 := eq_of_heq h.2
      omega
    ext
    · exact hM
    · exact heq_of_eq h.1
  · intro y hy
    refine ⟨Sigma.mk (y.1 + y.2) y.1, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range] at hy ⊢
      constructor <;> omega
    · ext <;> simp
  · intro x hx; rfl

/-- Gamma integral scaling: `∫₀^∞ t^{s-1} e^{-Mt} dt = Γ(s) M^{-s}` (Mellin scaling + Gamma integral, input of Theorem 16.4). -/
lemma mellinTransform_exp_neg_mul (M : ℝ) (s : ℂ) (hM : 0 < M) (hs : 0 < s.re) :
    mellinTransform (fun t => Complex.exp (-(M * t))) s = (M : ℂ) ^ (-s) * gammaFunc s := by
  unfold mellinTransform gammaFunc
  change mellin (fun t => Complex.exp (-(M * t))) s = (M : ℂ) ^ (-s) * Complex.Gamma s
  have hcomp : mellin (fun t => Complex.exp (-(M * t))) s = (M : ℂ) ^ (-s) • mellin (fun u => Complex.exp (-u)) s := by
    simpa [mul_comm] using mellin_comp_mul_left (fun u => Complex.exp (-u)) s hM
  rw [hcomp]
  rw [show mellin (fun u => Complex.exp (-u)) s = Complex.GammaIntegral s from by
    simpa [Complex.ofReal_exp] using (congrArg (fun g : ℂ → ℂ => g s) Complex.GammaIntegral_eq_mellin).symm]
  have hG : Complex.GammaIntegral s = Complex.Gamma s := (Complex.Gamma_eq_integral hs).symm
  rw [hG]
  rfl

/-- `t ↦ e^{-t}` is Mellin-convergent for `Re s > 0` (the Gamma-integral integrability on `(0,∞)`). -/
lemma mellinConvergent_exp_neg (s : ℂ) (hs : 0 < s.re) :
    MellinConvergent (fun t : ℝ => Complex.exp (-t)) s := by
  unfold MellinConvergent
  simpa [smul_eq_mul, mul_comm] using (Complex.GammaIntegral_convergent hs)

/-- `t ↦ e^{-Mt}` is Mellin-convergent for `M > 0`, `Re s > 0` (scaling of the Gamma integrand). -/
lemma mellinConvergent_exp_neg_mul (M : ℝ) (s : ℂ) (hM : 0 < M) (hs : 0 < s.re) :
    MellinConvergent (fun t : ℝ => Complex.exp (-(M * t))) s := by
  simpa [Complex.ofReal_mul, Complex.ofReal_neg] using
    (MellinConvergent.comp_mul_left (f := fun u : ℝ => Complex.exp (-u)) (s := s) hM).2
      (mellinConvergent_exp_neg s hs)

/-- Mellin transform is linear over a finite sum of decaying exponentials. This is the Fubini step
    of Theorem 16.4: the interchange of a finite sum with the `∫₀^∞` integral. -/
lemma mellin_finset_sum_exp_neg {ι : Type*} (s : Finset ι) (M : ι → ℝ) (c : ι → ℂ) (σ : ℂ)
    (hσ : 0 < σ.re) (hM : ∀ i ∈ s, 0 < M i) :
    mellin (fun t : ℝ => ∑ i ∈ s, c i * Complex.exp (-(M i * t))) σ =
      ∑ i ∈ s, c i * mellin (fun t : ℝ => Complex.exp (-(M i * t))) σ := by
  simp_rw [mellin]
  change (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (σ - 1) * (∑ i ∈ s, c i * Complex.exp (-((M i : ℂ) * (t : ℂ))))) =
    ∑ i ∈ s, c i * (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (σ - 1) * Complex.exp (-((M i : ℂ) * (t : ℂ))))
  simp_rw [Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum s]
  · apply Finset.sum_congr rfl
    intro i hi
    have hrew : (fun a : ℝ => (a : ℂ) ^ (σ - 1) * (c i * Complex.exp (-((M i : ℂ) * (a : ℂ))))) =
        (fun a : ℝ => c i * ((a : ℂ) ^ (σ - 1) * Complex.exp (-((M i : ℂ) * (a : ℂ))))) := by
      funext a
      ring
    rw [hrew]
    simp_rw [MeasureTheory.integral_const_mul]
  · intro i hi
    change MellinConvergent (fun t : ℝ => c i * Complex.exp (-((M i : ℂ) * (t : ℂ)))) σ
    simpa [smul_eq_mul] using
      (MellinConvergent.const_smul (mellinConvergent_exp_neg_mul (M i) σ (hM i hi) hσ) (c i))

/-- Finite Laplace–Mellin duality (Theorem 16.4, finite form on positive indices `Icc 1 K`):
    `∑_{m,n ∈ Icc 1 K} a_m b_n (m+n)^{-s} = (1/Γ(s)) ∫₀^∞ t^{s-1} A(t) B(t) dt`. -/
lemma finite_laplace_mellin (K : ℕ) (a b : ℕ → ℂ) (s : ℂ) (hs : 0 < s.re) :
    (∑ p ∈ (Finset.Icc 1 K).product (Finset.Icc 1 K), a p.1 * b p.2 * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)) =
      (1 / gammaFunc s) * mellin (fun t =>
        (∑ m ∈ Finset.Icc 1 K, a m * Complex.exp (-((m : ℝ) * t))) *
        (∑ n ∈ Finset.Icc 1 K, b n * Complex.exp (-((n : ℝ) * t)))) s := by
  let I : Finset ℕ := Finset.Icc 1 K
  let P : Finset (ℕ × ℕ) := I.product I
  have hG : gammaFunc s ≠ 0 := Complex.Gamma_ne_zero (by
    intro m hsm
    have hre : s.re = -↑m := by rw [hsm]; simp
    nlinarith)
  have hcancel : (gammaFunc s)⁻¹ * gammaFunc s = 1 := inv_mul_cancel₀ hG
  have hpos : ∀ p ∈ P, 0 < ((p.1 + p.2 : ℕ) : ℝ) := by
    intro p hp
    dsimp [P, I] at hp
    simp only [Finset.mem_product] at hp
    have hp1 : 0 < p.1 := by
      have h : p.1 ∈ Finset.Icc 1 K := hp.1
      rw [Finset.mem_Icc] at h
      exact Nat.succ_le_iff.mp h.1
    exact Nat.cast_pos.mpr (Nat.add_pos_left (Nat.pos_iff_ne_zero.mpr (ne_of_gt hp1)) p.2)
  have hexp : ∀ m n : ℕ, ∀ t : ℝ,
      Complex.exp (-(((m + n : ℕ) : ℝ) * t)) =
        Complex.exp (-((m : ℝ) * t)) * Complex.exp (-((n : ℝ) * t)) := by
    intro m n t
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hstep1_summand : ∀ p : ℕ × ℕ, p ∈ P →
      a p.1 * b p.2 * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s) =
        (1 / gammaFunc s) * (a p.1 * b p.2 * (((p.1 + p.2 : ℕ) : ℂ) ^ (-s) * gammaFunc s)) := by
    intro p hp
    calc
      a p.1 * b p.2 * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)
          = 1 * (a p.1 * b p.2 * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)) := by ring
      _ = (gammaFunc s)⁻¹ * gammaFunc s * (a p.1 * b p.2 * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)) := by
          rw [← hcancel]
      _ = (1 / gammaFunc s) * (a p.1 * b p.2 * (((p.1 + p.2 : ℕ) : ℂ) ^ (-s) * gammaFunc s)) := by
          rw [div_eq_mul_inv]
          ring
  have hstep1 : (∑ p ∈ P, a p.1 * b p.2 * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)) =
      ∑ p ∈ P, (1 / gammaFunc s) * (a p.1 * b p.2 * (((p.1 + p.2 : ℕ) : ℂ) ^ (-s) * gammaFunc s)) :=
    Finset.sum_congr rfl hstep1_summand
  have hstep2 : (∑ p ∈ P, (1 / gammaFunc s) * (a p.1 * b p.2 * (((p.1 + p.2 : ℕ) : ℂ) ^ (-s) * gammaFunc s))) =
      (1 / gammaFunc s) * (∑ p ∈ P, a p.1 * b p.2 * (((p.1 + p.2 : ℕ) : ℂ) ^ (-s) * gammaFunc s)) :=
    (Finset.mul_sum P (fun p => a p.1 * b p.2 * (((p.1 + p.2 : ℕ) : ℂ) ^ (-s) * gammaFunc s)) (1 / gammaFunc s)).symm
  have hstep3 : (1 / gammaFunc s) * (∑ p ∈ P, a p.1 * b p.2 * (((p.1 + p.2 : ℕ) : ℂ) ^ (-s) * gammaFunc s)) =
      (1 / gammaFunc s) * (∑ p ∈ P, a p.1 * b p.2 * mellin (fun t : ℝ => Complex.exp (-(((p.1 + p.2 : ℕ) : ℝ) * t))) s) := by
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    have hM := hpos p hp
    have hterm := (mellinTransform_exp_neg_mul ((p.1 + p.2 : ℕ) : ℝ) s hM hs).symm
    rw [← Complex.ofReal_natCast (p.1 + p.2)]
    rw [hterm]
    rfl
  have hstep4 : (1 / gammaFunc s) * (∑ p ∈ P, a p.1 * b p.2 * mellin (fun t : ℝ => Complex.exp (-(((p.1 + p.2 : ℕ) : ℝ) * t))) s) =
      (1 / gammaFunc s) * mellin (fun t => ∑ p ∈ P, (a p.1 * b p.2) * Complex.exp (-(((p.1 + p.2 : ℕ) : ℝ) * t))) s := by
    congr 1
    rw [mellin_finset_sum_exp_neg P (fun p => ((p.1 + p.2 : ℕ) : ℝ)) (fun p => a p.1 * b p.2) s hs hpos]
  have hstep5 : (1 / gammaFunc s) * mellin (fun t => ∑ p ∈ P, (a p.1 * b p.2) * Complex.exp (-(((p.1 + p.2 : ℕ) : ℝ) * t))) s =
      (1 / gammaFunc s) * mellin (fun t =>
        (∑ m ∈ I, a m * Complex.exp (-((m : ℝ) * t))) *
        (∑ n ∈ I, b n * Complex.exp (-((n : ℝ) * t)))) s := by
    congr 1
    apply congr_arg (fun f => mellin f s)
    funext t
    calc
      ∑ p ∈ P, (a p.1 * b p.2) * Complex.exp (-(((p.1 + p.2 : ℕ) : ℝ) * t))
          = ∑ m ∈ I, ∑ n ∈ I, (a m * b n) * Complex.exp (-(((m + n : ℕ) : ℝ) * t)) :=
              Finset.sum_product' I I (fun m n => (a m * b n) * Complex.exp (-(((m + n : ℕ) : ℝ) * t)))
      _ = ∑ m ∈ I, ∑ n ∈ I, (a m * Complex.exp (-((m : ℝ) * t))) * (b n * Complex.exp (-((n : ℝ) * t))) := by
              apply Finset.sum_congr rfl
              intro m hm
              apply Finset.sum_congr rfl
              intro n hn
              rw [hexp m n t]
              ring
      _ = (∑ m ∈ I, a m * Complex.exp (-((m : ℝ) * t))) * (∑ n ∈ I, b n * Complex.exp (-((n : ℝ) * t))) :=
              (Finset.sum_mul_sum I I (fun m => a m * Complex.exp (-((m : ℝ) * t))) (fun n => b n * Complex.exp (-((n : ℝ) * t)))).symm
  exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))

/-- Theorem 16.4 (Laplace–Mellin duality, finite form): for finite sequences a, b on `Icc 1 K`,
    `∑_{m,n} a_m b_n (m+n)^{-s} = (1/Γ(s)) ∫₀^∞ t^{s-1} A(t) B(t) dt`, where
    `A(t) = ∑_m a_m e^{-mt}`, `B(t) = ∑_n b_n e^{-nt}` (`Re s > 0`). -/
theorem laplace_mellin_duality (a : ℕ → ℂ) (b : ℕ → ℂ) (s : ℂ) (K : ℕ) (hs : 0 < s.re) :
    (∑ m ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Icc 1 K, a m * b n * ((m + n : ℕ) : ℂ) ^ (-s)) =
      (1 / gammaFunc s) * mellinTransform (fun t =>
        (∑ m ∈ Finset.Icc 1 K, a m * Complex.exp (-((m : ℝ) * t))) *
        (∑ n ∈ Finset.Icc 1 K, b n * Complex.exp (-((n : ℝ) * t)))) s := by
  rw [← Finset.sum_product' (s := Finset.Icc 1 K) (t := Finset.Icc 1 K) (f := fun m n => a m * b n * ((m + n : ℕ) : ℂ) ^ (-s))]
  change (∑ p ∈ (Finset.Icc 1 K).product (Finset.Icc 1 K), a p.1 * b p.2 * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)) =
    (1 / gammaFunc s) * mellin (fun t => (∑ m ∈ Finset.Icc 1 K, a m * Complex.exp (-((m : ℝ) * t))) * (∑ n ∈ Finset.Icc 1 K, b n * Complex.exp (-((n : ℝ) * t)))) s
  exact finite_laplace_mellin K a b s hs

/-- Corollary 16.6 (Mellin–Barnes form, finite): `C(s)Γ(s) = ∫₀^∞ t^{s−1}A(t)B(t)dt` (the Barnes
    form of Theorem 16.4). -/
theorem mellin_barnes_form (a : ℕ → ℂ) (b : ℕ → ℂ) (s : ℂ) (K : ℕ) (hs : 0 < s.re) :
    gammaFunc s * (∑ m ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Icc 1 K, a m * b n * ((m + n : ℕ) : ℂ) ^ (-s)) =
      mellinTransform (fun t =>
        (∑ m ∈ Finset.Icc 1 K, a m * Complex.exp (-((m : ℝ) * t))) *
        (∑ n ∈ Finset.Icc 1 K, b n * Complex.exp (-((n : ℝ) * t)))) s := by
  rw [laplace_mellin_duality a b s K hs]
  rw [← mul_assoc]
  rw [show gammaFunc s * (1 / gammaFunc s) = 1 from by
    rw [one_div]
    exact mul_inv_cancel₀ (Complex.Gamma_ne_zero (by
      intro m hsm
      have hre : s.re = -↑m := by
        rw [hsm]
        simp
      nlinarith))]
  simp

/-- (16.5): `D_{3,1}(s) = (1/Γ(s)) ∫₀^∞ t^{s−1} E₁(t) L₃(t)dt` (`Re s > 2`). -/
theorem D31_laplace_mellin (N : ℕ) (s : ℂ) (hs : 2 < s.re) :
    D31 N s = (1 / gammaFunc s) * mellinTransform (fun t => E1t N t * L3t N t) s := by
  have hs' : 0 < s.re := by linarith
  unfold D31
  rw [finite_laplace_mellin N (fun m => (vaughanLambda3 N m : ℂ)) (rhoWeight N) s hs']
  congr 1
  unfold L3t E1t
  change mellin (fun t => (∑ m ∈ Finset.Icc 1 N, (vaughanLambda3 N m : ℂ) * Complex.exp (-((m : ℝ) * t))) *
      (∑ n ∈ Finset.Icc 1 N, rhoWeight N n * Complex.exp (-((n : ℝ) * t)))) s =
    mellin (fun t => (∑ n ∈ Finset.Icc 1 N, rhoWeight N n * Complex.exp (-((n : ℝ) * t))) *
      (∑ n ∈ Finset.Icc 1 N, (vaughanLambda3 N n : ℂ) * Complex.exp (-((n : ℝ) * t)))) s
  apply congr_arg (fun f : ℝ → ℂ => mellin f s)
  funext t
  ring

/-- (16.6): `D_{3,3}(s) = (1/Γ(s)) ∫₀^∞ t^{s−1} L₃(t)²dt` (`Re s > 2`). -/
theorem D33_laplace_mellin (N : ℕ) (s : ℂ) (hs : 2 < s.re) :
    D33 N s = (1 / gammaFunc s) * mellinTransform (fun t => L3t N t * L3t N t) s := by
  have hs' : 0 < s.re := by linarith
  unfold D33
  rw [finite_laplace_mellin N (fun m => (vaughanLambda3 N m : ℂ)) (fun n => (vaughanLambda3 N n : ℂ)) s hs']
  congr 1

/-- The Laplace sum `L₁(t) = Σ_{1≤n≤N} Λ₁(n) e^{−nt}` (Type I analogue of Definition 16.4). -/
def L1t (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (vaughanLambda1 N n : ℂ) * Complex.exp (-((n : ℝ) * t))

/-- The Laplace sum `L₂(t) = Σ_{1≤n≤N} Λ₂(n) e^{−nt}` (Type I (short sum) analogue of Definition 16.4). -/
def L2t (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (vaughanLambda2 N n : ℂ) * Complex.exp (-((n : ℝ) * t))

/-- `D_{1,1}(s) = Σ_{m,n≤N} Λ₁(m)ρ_n(m+n)^{-s}` (Type I analogue of Definition 16.4). -/
def D11 (N : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
    (vaughanLambda1 N p.1 : ℂ) * rhoWeight N p.2 * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)

/-- `D_{2,1}(s) = Σ_{m,n≤N} Λ₂(m)ρ_n(m+n)^{-s}` (Type I (short sum) analogue of Definition 16.4). -/
def D21 (N : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
    (vaughanLambda2 N p.1 : ℂ) * rhoWeight N p.2 * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)

/-- (16.5) for `(1,1)`: `D_{1,1}(s) = (1/Γ(s))∫₀^∞ t^{s−1}L₁(t)E₁(t)dt` (`Re s > 2`). -/
theorem D11_laplace_mellin (N : ℕ) (s : ℂ) (hs : 2 < s.re) :
    D11 N s = (1 / gammaFunc s) * mellinTransform (fun t => L1t N t * E1t N t) s := by
  have hs' : 0 < s.re := by linarith
  unfold D11
  rw [finite_laplace_mellin N (fun m => (vaughanLambda1 N m : ℂ)) (rhoWeight N) s hs']
  congr 1

/-- (16.5) for `(2,1)`: `D_{2,1}(s) = (1/Γ(s))∫₀^∞ t^{s−1}L₂(t)E₁(t)dt` (`Re s > 2`). -/
theorem D21_laplace_mellin (N : ℕ) (s : ℂ) (hs : 2 < s.re) :
    D21 N s = (1 / gammaFunc s) * mellinTransform (fun t => L2t N t * E1t N t) s := by
  have hs' : 0 < s.re := by linarith
  unfold D21
  rw [finite_laplace_mellin N (fun m => (vaughanLambda2 N m : ℂ)) (rhoWeight N) s hs']
  congr 1

/-! ## Major-arc decomposition tools (copied from Ch21) -/

lemma paramQ_gt_one (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ)) : 1 < paramQ N := by
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hPpos : (0:ℝ) < paramP N := by linarith
  have hNpos : (0:ℝ) < (N:ℝ) := by nlinarith [hP1]
  have hQ : paramQ N = (N:ℝ)/paramP N := by unfold paramQ arcScale; rfl
  rw [hQ, lt_div_iff₀ hPpos]
  nlinarith

lemma paramDelta_eq (N q : ℕ) (hq : q ≠ 0) (hN : 2 * paramP N * paramP N ≤ (N:ℝ)) :
    paramDelta N q = (paramP N)/((q:ℝ)*(N:ℝ)) := by
  have hqR : ((q:ℝ)) ≠ 0 := by exact_mod_cast hq
  have hPpos : (0:ℝ) < paramP N := by linarith [paramP_ge_one N]
  have hNpos : (0:ℝ) < (N:ℝ) := by nlinarith [paramP_ge_one N]
  unfold paramDelta paramQ arcScale paramP
  field_simp
set_option maxHeartbeats 1600000 in
lemma majorArc_eq_Icc (N q a : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ))
    (hq : 1 ≤ q) (ha1 : 1 ≤ a) (haq : a < q) :
    majorArc N q a = Set.Icc ((a:ℝ)/(q:ℝ) - paramDelta N q) ((a:ℝ)/(q:ℝ) + paramDelta N q) := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hPpos : (0:ℝ) < paramP N := by linarith
  have hNpos : (0:ℝ) < (N:ℝ) := by nlinarith [hP1]
  have haR : (1:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha1
  have hqR1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have haqR : (a:ℝ) < (q:ℝ) := by exact_mod_cast haq
  set δ := paramDelta N q with hδ
  have hδeq : δ = (paramP N)/((q:ℝ)*(N:ℝ)) := paramDelta_eq N q hq0 hN
  have hδpos : 0 < δ := by rw [hδeq]; positivity
  -- δ ≤ 1/2
  have hδhalf : δ ≤ 1/2 := by
    rw [hδeq, div_le_iff₀ (by positivity : (0:ℝ) < (q:ℝ)*(N:ℝ))]
    have h1 : 2 * paramP N ≤ (N:ℝ) := by nlinarith [hN]
    have h2 : (N:ℝ) ≤ (q:ℝ) * (N:ℝ) := by nlinarith [hqR1, hNpos]
    nlinarith [h1, h2]
  -- δ ≤ a/q (and strictly)
  have hδa : δ ≤ (a:ℝ)/(q:ℝ) := by
    rw [hδeq, div_le_div_iff₀ (by positivity : (0:ℝ) < (q:ℝ)*(N:ℝ)) hqR]
    have h1 : paramP N ≤ (a:ℝ) * (N:ℝ) := by
      have h2 : paramP N ≤ (N:ℝ) := by nlinarith [hN]
      have h3 : (N:ℝ) ≤ (a:ℝ) * (N:ℝ) := by nlinarith [haR, hNpos]
      linarith
    nlinarith [h1, hqR, hPpos, hNpos]
  have hPN_strict : paramP N < (N:ℝ) := by
    have h1 : paramP N ≤ paramP N * paramP N := by nlinarith [hP1]
    nlinarith [h1, hN]
  have hδa_strict : δ < (a:ℝ)/(q:ℝ) := by
    rw [hδeq, div_lt_div_iff₀ (by positivity : (0:ℝ) < (q:ℝ)*(N:ℝ)) hqR]
    have h1 : paramP N < (a:ℝ) * (N:ℝ) := by
      have h2 : (N:ℝ) ≤ (a:ℝ) * (N:ℝ) := by nlinarith [haR, hNpos]
      linarith
    nlinarith [h1, hqR, hPpos]
  -- δ ≤ 1 − a/q (and strictly)
  have hδb : δ ≤ 1 - (a:ℝ)/(q:ℝ) := by
    have hq1 : (1:ℝ) ≤ (q:ℝ) := hqR1
    have hsub : (1:ℝ) - (a:ℝ)/(q:ℝ) = ((q:ℝ) - (a:ℝ))/(q:ℝ) := by field_simp
    rw [hsub, hδeq, div_le_div_iff₀ (by positivity : (0:ℝ) < (q:ℝ)*(N:ℝ)) hqR]
    have h1 : (1:ℝ) ≤ (q:ℝ) - (a:ℝ) := by
      have h2 : a + 1 ≤ q := by omega
      have h3 : ((a+1:ℕ):ℝ) ≤ (q:ℝ) := by exact_mod_cast h2
      push_cast at h3
      linarith
    have h2 : paramP N ≤ ((q:ℝ) - (a:ℝ)) * (N:ℝ) := by
      have h3 : (N:ℝ) ≤ ((q:ℝ) - (a:ℝ)) * (N:ℝ) := by nlinarith [h1, hNpos]
      have h4 : paramP N ≤ (N:ℝ) := by nlinarith [hN]
      linarith
    nlinarith [h2, hqR, hNpos]
  have hδb_strict : δ < 1 - (a:ℝ)/(q:ℝ) := by
    have hsub : (1:ℝ) - (a:ℝ)/(q:ℝ) = ((q:ℝ) - (a:ℝ))/(q:ℝ) := by field_simp
    rw [hsub, hδeq, div_lt_div_iff₀ (by positivity : (0:ℝ) < (q:ℝ)*(N:ℝ)) hqR]
    have h1 : (1:ℝ) ≤ (q:ℝ) - (a:ℝ) := by
      have h2 : a + 1 ≤ q := by omega
      have h3 : ((a+1:ℕ):ℝ) ≤ (q:ℝ) := by exact_mod_cast h2
      push_cast at h3
      linarith
    have h2 : paramP N < ((q:ℝ) - (a:ℝ)) * (N:ℝ) := by
      have h3 : (N:ℝ) ≤ ((q:ℝ) - (a:ℝ)) * (N:ℝ) := by nlinarith [h1, hNpos]
      linarith
    nlinarith [h2, hqR, hNpos]
  have haq0 : (0:ℝ) < (a:ℝ)/(q:ℝ) := by positivity
  have haq1 : (a:ℝ)/(q:ℝ) < 1 := by
    rw [div_lt_one hqR]; linarith
  ext x
  constructor
  · -- ∈ majorArc → ∈ Icc
    intro hx
    obtain ⟨hx0, hx1, hxdist⟩ := hx
    rw [distToInteger_le_iff_exists] at hxdist
    obtain ⟨n, hn⟩ := hxdist
    have hxn : n = 0 := by
      rcases lt_trichotomy n 0 with hlt | heq | hgt
      · have h1 : (n:ℤ) ≤ -1 := by omega
        have h2 : ((n:ℤ):ℝ) ≤ -1 := by exact_mod_cast h1
        have h3 : x - (a:ℝ)/(q:ℝ) ≤ -1 + δ := by
          have := (abs_le.mp hn).2
          linarith
        have h4 : (a:ℝ)/(q:ℝ) - 1 + δ < 0 := by linarith [hδb_strict]
        linarith
      · exact heq
      · have h1 : (1:ℤ) ≤ n := by omega
        have h2 : ((1:ℤ):ℝ) ≤ ((n:ℤ):ℝ) := by exact_mod_cast h1
        have h3 : x - (a:ℝ)/(q:ℝ) ≥ 1 - δ := by
          have h0 : -δ ≤ x - (a:ℝ)/(q:ℝ) - ((n:ℤ):ℝ) := (abs_le.mp hn).1
          have h2' : (1:ℝ) ≤ ((n:ℤ):ℝ) := by exact_mod_cast h1
          linarith [h0, h2']
        linarith
    subst hxn
    have h2 : |x - (a:ℝ)/(q:ℝ) - ((0:ℤ):ℝ)| ≤ δ := hn
    simp only [Int.cast_zero, sub_zero] at h2
    rw [abs_le] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  · -- ∈ Icc → ∈ majorArc
    intro hx
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · linarith [hδa]
    · linarith [hδb]
    · apply le_trans (distToInteger_le_abs _) 
      rw [abs_le]
      constructor <;> linarith [hx1, hx2]

set_option maxHeartbeats 1600000 in
lemma volume_majorArc_pos (N q a : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ))
    (hq : 1 ≤ q) (ha1 : 1 ≤ a) (haq : a < q) :
    MeasureTheory.volume (majorArc N q a) = ENNReal.ofReal (2 * paramDelta N q) := by
  rw [majorArc_eq_Icc N q a hN hq ha1 haq, Real.volume_Icc]
  congr 1
  ring

set_option maxHeartbeats 1600000 in
lemma majorArc_one_zero (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ)) :
    majorArc N 1 0 = Set.Icc (0:ℝ) (paramDelta N 1) ∪ Set.Icc (1 - paramDelta N 1) (1:ℝ) := by
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hPpos : (0:ℝ) < paramP N := by linarith
  have hNpos : (0:ℝ) < (N:ℝ) := by nlinarith [hP1]
  have hδeq : paramDelta N 1 = (paramP N)/(N:ℝ) := by
    have := paramDelta_eq N 1 (by norm_num) hN
    simpa using this
  have hδpos : 0 < paramDelta N 1 := by rw [hδeq]; positivity
  have hδhalf : paramDelta N 1 ≤ 1/2 := by
    rw [hδeq, div_le_iff₀ hNpos]
    have h1 : 2 * paramP N ≤ (N:ℝ) := by nlinarith [hN]
    nlinarith
  ext x
  constructor
  · intro hx
    obtain ⟨hx0, hx1, hxdist⟩ := hx
    simp only [Nat.cast_one, Nat.cast_zero, zero_div, sub_zero] at hxdist
    have hmin := distToInteger_eq_min_sub x hx0 hx1
    rw [hmin] at hxdist
    rcases min_le_iff.mp hxdist with h | h
    · left; exact ⟨hx0, h⟩
    · right; exact ⟨by linarith, hx1⟩
  · intro hx
    rcases hx with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · refine ⟨hx0, by linarith [hδhalf], ?_⟩
      simp only [Nat.cast_one, Nat.cast_zero, zero_div, sub_zero]
      rw [distToInteger_eq_min_sub x hx0 (by linarith [hδhalf])]
      exact le_trans (min_le_left _ _) hx1
    · refine ⟨by linarith [hδhalf], hx1, ?_⟩
      simp only [Nat.cast_one, Nat.cast_zero, zero_div, sub_zero]
      rw [distToInteger_eq_min_sub x (by linarith [hδhalf]) hx1]
      exact le_trans (min_le_right _ _) (by linarith)

lemma volume_majorArc_one_zero (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ)) :
    MeasureTheory.volume (majorArc N 1 0) = ENNReal.ofReal (2 * paramDelta N 1) := by
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hPpos : (0:ℝ) < paramP N := by linarith
  have hNpos : (0:ℝ) < (N:ℝ) := by nlinarith [hP1]
  have hδeq : paramDelta N 1 = (paramP N)/(N:ℝ) := by
    have := paramDelta_eq N 1 (by norm_num) hN
    simpa using this
  have hδpos : 0 < paramDelta N 1 := by rw [hδeq]; positivity
  have hδhalf : paramDelta N 1 ≤ 1/2 := by
    rw [hδeq, div_le_iff₀ hNpos]
    have h1 : 2 * paramP N ≤ (N:ℝ) := by nlinarith [hN]
    nlinarith
  rw [majorArc_one_zero N hN]
  rcases lt_or_eq_of_le hδhalf with hlt | heq
  · have hdisj : Disjoint (Set.Icc (0:ℝ) (paramDelta N 1)) (Set.Icc (1 - paramDelta N 1) (1:ℝ)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [Set.mem_Icc] at hx1 hx2
      linarith [hx1.2, hx2.1]
    rw [MeasureTheory.measure_union hdisj measurableSet_Icc]
    rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring
  · rw [heq]
    have hunion : Set.Icc (0:ℝ) (1/2) ∪ Set.Icc (1 - 1/2) (1:ℝ) = Set.Icc (0:ℝ) 1 := by
      have h12 : (1:ℝ) - 1/2 = 1/2 := by norm_num
      rw [h12]
      ext y
      simp only [Set.mem_union, Set.mem_Icc]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
      · rintro ⟨h1, h2⟩
        rcases le_total y (1/2) with h | h
        · left; exact ⟨h1, h⟩
        · right; exact ⟨by linarith, h2⟩
    rw [hunion, Real.volume_Icc]
    congr 1
    norm_num

/-! ## Major arc disjointness -/

set_option maxHeartbeats 1600000 in
lemma majorArc_disjoint (N q a q' a' : ℕ) (hstrict : 2 * paramP N * paramP N < (N:ℝ))
    (hq : 0 < q) (hq' : 0 < q') (hqP : (q:ℝ) ≤ paramP N) (hq'P : (q':ℝ) ≤ paramP N)
    (ha : a < q) (ha' : a' < q')
    (hc : Nat.Coprime a q) (hc' : Nat.Coprime a' q')
    (hne : (q,a) ≠ (q',a')) :
    Disjoint (majorArc N q a) (majorArc N q' a') := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  obtain ⟨h1a, h1b, h1d⟩ := hx1
  obtain ⟨h2a, h2b, h2d⟩ := hx2
  -- triangle inequality
  have htri : distToInteger ((a:ℝ)/(q:ℝ) - (a':ℝ)/(q':ℝ))
      ≤ distToInteger (x - (a:ℝ)/(q:ℝ)) + distToInteger (x - (a':ℝ)/(q':ℝ)) := by
    have h := distToInteger_add_le (-(x - (a:ℝ)/(q:ℝ))) (x - (a':ℝ)/(q':ℝ))
    rw [show -(x - (a:ℝ)/(q:ℝ)) + (x - (a':ℝ)/(q':ℝ)) = (a:ℝ)/(q:ℝ) - (a':ℝ)/(q':ℝ) by ring] at h
    rw [distToInteger_neg] at h
    exact h
  have hsum : distToInteger (x - (a:ℝ)/(q:ℝ)) + distToInteger (x - (a':ℝ)/(q':ℝ))
      ≤ paramDelta N q + paramDelta N q' := by linarith
  have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hq'R : (0:ℝ) < (q':ℝ) := by exact_mod_cast hq'
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hPpos : (0:ℝ) < paramP N := by linarith
  have hNpos : (0:ℝ) < (N:ℝ) := by nlinarith [hP1]
  have hqne : q ≠ 0 := Nat.ne_of_gt hq
  have hq'ne : q' ≠ 0 := Nat.ne_of_gt hq'
  by_cases hqq : q = q'
  · -- same q
    subst hqq
    have hane : a ≠ a' := by
      intro h; exact hne (by rw [h])
    have hcs : 1 / ((q:ℝ) * (q:ℝ)) < distToInteger ((a:ℝ)/(q:ℝ) - (a':ℝ)/(q:ℝ)) :=
      center_separation_strict q a a' hq ha ha' hane
    have h2δ : paramDelta N q + paramDelta N q < 1 / ((q:ℝ) * (q:ℝ)) := by
      have hδ : paramDelta N q = (paramP N)/((q:ℝ)*(N:ℝ)) := paramDelta_eq N q hqne (le_of_lt hstrict)
      rw [show paramDelta N q + paramDelta N q = 2*(paramDelta N q) from by ring, hδ]
      rw [show 2*((paramP N)/((q:ℝ)*(N:ℝ))) = (2*paramP N)/((q:ℝ)*(N:ℝ)) from by ring]
      rw [div_lt_div_iff₀ (by positivity : (0:ℝ) < (q:ℝ)*(N:ℝ)) (by positivity : (0:ℝ) < (q:ℝ)*(q:ℝ))]
      -- 2P·q² < q·N·q  ⟺  2Pq < N
      have h1 : 2 * paramP N * (q:ℝ) < (N:ℝ) := by
        have h2 : (q:ℝ) ≤ paramP N := hqP
        nlinarith [hstrict, hqR, hPpos]
      nlinarith [h1, hqR, hNpos]
    linarith
  · -- different q
    have hcs : 1 / ((q:ℝ) * (q':ℝ)) ≤ distToInteger ((a:ℝ)/(q:ℝ) - (a':ℝ)/(q':ℝ)) :=
      center_separation q q' a a' hqne hq'ne ha ha' hc hc' hne
    have hhw : paramDelta N q + paramDelta N q' < 1 / ((q:ℝ) * (q':ℝ)) :=
      halfwidth_bound_strict N (le_of_lt hstrict) q q' hqP hq'P hq hq' hqq
    linarith

/-! ## Major arcs as a finite union -/

/-- Indexing `majorArcs` as a finite union -/
noncomputable def majorArcIndex (N : ℕ) : Finset (ℕ × ℕ) :=
  (((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q))).biUnion
    (fun q => ((Finset.range q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a)))

lemma mem_majorArcIndex {N : ℕ} {p : ℕ × ℕ} :
    p ∈ majorArcIndex N ↔ 1 ≤ p.1 ∧ p.1 ≤ Nat.floor (paramP N) ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1 := by
  unfold majorArcIndex
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hp⟩
    rw [Finset.mem_filter, Finset.mem_range] at hq
    rw [Finset.mem_image] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    rw [Finset.mem_filter, Finset.mem_range] at ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · exact ha.1
    · exact ha.2
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨p.1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · rw [Finset.mem_image]
      exact ⟨p.2, by rw [Finset.mem_filter, Finset.mem_range]; exact ⟨h3, h4⟩, rfl⟩

set_option maxHeartbeats 1600000 in
lemma majorArcs_eq_biUnion (N : ℕ) :
    majorArcs N = ⋃ p ∈ majorArcIndex N, majorArc N p.1 p.2 := by
  ext x
  constructor
  · intro hx
    simp only [majorArcs, Set.mem_ofPred_eq] at hx
    have hx' : 0 ≤ x ∧ x ≤ 1 ∧ ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ arcCutoff N ∧
        ∃ a : ℕ, a < q ∧ Nat.Coprime a q ∧
          distToInteger (x - (a : ℝ) / (q : ℝ)) ≤ arcHalfWidth N q := by
      simpa [majorArcs] using hx
    rcases hx' with ⟨hx0, hx1, ⟨q, hq1, hqP, ⟨a, haq, hcop, hdist⟩⟩⟩
    -- q ≤ ⌊P⌋
    have hfloor : q ≤ Nat.floor (paramP N) := Nat.le_floor hqP
    refine Set.mem_iUnion.mpr ⟨(q, a), ?_⟩
    refine Set.mem_iUnion.mpr ⟨?_, ?_⟩
    · rw [mem_majorArcIndex]
      exact ⟨hq1, hfloor, haq, hcop⟩
    · exact ⟨hx0, hx1, hdist⟩
  · intro hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨p, hp⟩ := hx
    rw [Set.mem_iUnion] at hp
    obtain ⟨hpS, hpx⟩ := hp
    rw [mem_majorArcIndex] at hpS
    obtain ⟨h1, h2, h3, h4⟩ := hpS
    obtain ⟨hx0, hx1, hxdist⟩ := hpx
    have hqP : (p.1:ℝ) ≤ paramP N := by
      have h := Nat.floor_le (le_of_lt (by
        have := paramP_ge_one N
        linarith : (0:ℝ) < paramP N))
      have h3' : (p.1:ℝ) ≤ (Nat.floor (paramP N) : ℝ) := by exact_mod_cast h2
      linarith
    exact ⟨hx0, hx1, p.1, h1, hqP, p.2, h3, h4, hxdist⟩

/-! ## Volume of the major arcs -/

lemma two_delta_eq (N q : ℕ) (hq : 0 < q) (hN : 2 * paramP N * paramP N ≤ (N:ℝ)) :
    2 * paramDelta N q = (2 / paramQ N) * (1 / (q:ℝ)) := by
  have hqR : ((q:ℝ)) ≠ 0 := by positivity
  have hQ : paramQ N ≠ 0 := by
    have := paramQ_gt_one N hN
    linarith
  unfold paramDelta
  field_simp

set_option maxHeartbeats 2000000 in
lemma volume_majorArc_index (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N:ℝ)) :
    MeasureTheory.volume (majorArcs N)
      = ENNReal.ofReal ((2 / paramQ N) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          (Nat.totient q : ℝ)/(q:ℝ))) := by
  have hNle : 2 * paramP N * paramP N ≤ (N:ℝ) := le_of_lt hstrict
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hPpos : (0:ℝ) < paramP N := by linarith
  have hNpos : (0:ℝ) < (N:ℝ) := by nlinarith [hP1]
  have hQpos : (0:ℝ) < paramQ N := by linarith [paramQ_gt_one N hNle]
  rw [majorArcs_eq_biUnion]
  have hvol : ∀ p ∈ majorArcIndex N, MeasureTheory.volume (majorArc N p.1 p.2)
      = ENNReal.ofReal (2 * paramDelta N p.1) := by
    rintro ⟨q, a⟩ hp
    rw [mem_majorArcIndex] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    by_cases h0 : a = 0
    · subst h0
      have hq1 : q = 1 := by
        have hc : Nat.Coprime 0 q := h4
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_zero_left] at hc
        exact hc
      subst hq1
      simpa using volume_majorArc_one_zero N hNle
    · have h2pos : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr h0
      exact volume_majorArc_pos N q a hNle h1 h2pos h3
  have hms : ∀ p ∈ majorArcIndex N, MeasurableSet (majorArc N p.1 p.2) := by
    rintro ⟨q, a⟩ hp
    rw [mem_majorArcIndex] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    by_cases h0 : a = 0
    · subst h0
      have hq1 : q = 1 := by
        have hc : Nat.Coprime 0 q := h4
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_zero_left] at hc
        exact hc
      subst hq1
      rw [majorArc_one_zero N hNle]
      exact measurableSet_Icc.union measurableSet_Icc
    · have h2pos : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr h0
      rw [majorArc_eq_Icc N q a hNle h1 h2pos h3]
      exact measurableSet_Icc
  have hpd : Set.PairwiseDisjoint (↑(majorArcIndex N) : Set (ℕ × ℕ)) (fun p : ℕ × ℕ => majorArc N p.1 p.2) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe] at hp hq
    rw [mem_majorArcIndex] at hp hq
    obtain ⟨h1, h2, h3, h4⟩ := hp
    obtain ⟨h1', h2', h3', h4'⟩ := hq
    have hfloor : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le (le_of_lt hPpos)
    have hqP : (p.1:ℝ) ≤ paramP N := by
      have : (p.1:ℝ) ≤ (Nat.floor (paramP N) : ℝ) := by exact_mod_cast h2
      linarith
    have hq'P : (q.1:ℝ) ≤ paramP N := by
      have : (q.1:ℝ) ≤ (Nat.floor (paramP N) : ℝ) := by exact_mod_cast h2'
      linarith
    have hne : (p.1, p.2) ≠ (q.1, q.2) := by
      intro h
      apply hpq
      rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q)]
      exact h
    exact majorArc_disjoint N p.1 p.2 q.1 q.2 hstrict h1 h1' hqP hq'P h3 h3' h4 h4' hne
  rw [MeasureTheory.measure_biUnion_finset hpd hms]
  rw [Finset.sum_congr rfl (fun p hp => hvol p hp)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p hp => by
    rw [mem_majorArcIndex] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    rw [two_delta_eq N p.1 h1 hNle]
    positivity)]
  congr 1
  have hsplit : (∑ p ∈ majorArcIndex N, 2 * paramDelta N p.1)
      = ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), 2 * paramDelta N q := by
    unfold majorArcIndex
    rw [Finset.sum_biUnion (f := fun p : ℕ × ℕ => 2 * paramDelta N p.1) (fun i hi j hj hij => by
      simp only [Function.onFun, Function.comp]
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [Finset.mem_image] at hp hp'
      obtain ⟨a, ha, rfl⟩ := hp
      obtain ⟨b, hb, hb2⟩ := hp'
      exact hij ((Prod.mk.injEq j b i a).mp hb2).1.symm)]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.sum_image (f := fun p : ℕ × ℕ => 2 * paramDelta N p.1)
      (fun x hx y hy hxy => (Prod.mk.injEq q x q y).mp hxy |>.2)]
  rw [hsplit]
  have hcard : ∀ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), 2 * paramDelta N q)
        = (Nat.totient q : ℝ) * (2 * paramDelta N q) := by
    intro q hq
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilter : ((Finset.range q).filter (fun a => Nat.Coprime a q))
        = ((Finset.range q).filter (fun a => q.Coprime a)) := by
      apply Finset.filter_congr
      intro a ha
      exact Nat.coprime_comm
    rw [hfilter]
    exact_mod_cast (Nat.totient_eq_card_coprime q).symm
  rw [Finset.sum_congr rfl hcard]
  have hphi : ∀ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      (Nat.totient q : ℝ) * (2 * paramDelta N q) = ((2 / paramQ N) * (1/(q:ℝ))) * (Nat.totient q : ℝ) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [two_delta_eq N q hq.2 hNle]
    ring
  rw [Finset.sum_congr rfl hphi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  ring

/-! ## Volume of minor arcs and kappa(0) -/

lemma majorArcs_subset_Icc (N : ℕ) : majorArcs N ⊆ Set.Icc (0:ℝ) 1 := by
  intro x hx
  exact ⟨hx.1, hx.2.1⟩

set_option maxHeartbeats 1600000 in
lemma volume_minorArcs (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N:ℝ)) :
    MeasureTheory.volume (minorArcs N) = 1 - MeasureTheory.volume (majorArcs N) := by
  have hNle : 2 * paramP N * paramP N ≤ (N:ℝ) := le_of_lt hstrict
  have hvol : MeasureTheory.volume (majorArcs N) ≠ ⊤ := by
    rw [volume_majorArc_index N hstrict]
    exact ENNReal.ofReal_ne_top
  unfold minorArcs
  change MeasureTheory.volume (Set.Icc (0:ℝ) 1 \ majorArcs N) = 1 - MeasureTheory.volume (majorArcs N)
  rw [MeasureTheory.measure_diff (majorArcs_subset_Icc N) (majorArcs_measurable N).nullMeasurableSet hvol]
  rw [Real.volume_Icc]
  norm_num

/-! ## Volume bound for major arcs (Step B tool) -/

/-- Measure upper bound for the major arcs: `|𝔐| ≤ (2/Q)·(P+1)` -/
lemma volume_majorArcs_le (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N:ℝ)) :
    MeasureTheory.volume (majorArcs N) ≤ ENNReal.ofReal (2 / paramQ N * (paramP N + 1)) := by
  rw [volume_majorArc_index N hstrict]
  apply ENNReal.ofReal_le_ofReal
  have hQ1 : (1:ℝ) < paramQ N := paramQ_gt_one N (le_of_lt hstrict)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
        (Nat.totient q : ℝ)/(q:ℝ))
      ≤ (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q), (1:ℝ)) := by
        apply Finset.sum_le_sum
        intro q hq
        rw [Finset.mem_filter] at hq
        obtain ⟨-, hq0⟩ := hq
        rw [div_le_one (by exact_mod_cast hq0)]
        exact_mod_cast Nat.totient_le q
    _ = (((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).card : ℝ) := by simp
    _ ≤ ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) := by
        have hc : ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).card
            ≤ (Finset.range (Nat.floor (paramP N) + 1)).card := Finset.card_filter_le _ _
        calc (((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).card : ℝ)
            ≤ ((Finset.range (Nat.floor (paramP N) + 1)).card : ℝ) := by exact_mod_cast hc
          _ = ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) := by rw [Finset.card_range]
    _ ≤ paramP N + 1 := by
        have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
        have hPpos : (0:ℝ) < paramP N := by linarith
        have hfl : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le (le_of_lt hPpos)
        have : ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) = (Nat.floor (paramP N) : ℝ) + 1 := by push_cast; ring
        rw [this]; linarith



/-! ## Step B.1: decomposition of the major-arc F1^2 integral -/

lemma cont_e_nat (n : ℕ) : Continuous (fun α : ℝ => e (α * (n:ℝ))) := by
  have h : Continuous (fun α : ℝ => e ((n:ℝ) * α)) := continuous_e_term _
  refine h.congr (fun α => ?_)
  simp only [mul_comm]

set_option maxHeartbeats 1600000 in
/-- **Step B.1**:`∫_M F₁²e = ∫_M F²e − 2∫_M F(F−F₁)e + ∫_M (F−F₁)²e` -/
lemma integral_F1_sq_majorArc_decomp (N : ℕ) :
    (∫ α in majorArcs N, F1 N α * F1 N α * e (-(N:ℝ)*α))
      = (∫ α in majorArcs N, F N α * F N α * e (-(N:ℝ)*α))
        - 2 * (∫ α in majorArcs N, F N α * (F N α - F1 N α) * e (-(N:ℝ)*α))
        + (∫ α in majorArcs N, (F N α - F1 N α) * (F N α - F1 N α) * e (-(N:ℝ)*α)) := by
  have hmaj : majorArcs N ⊆ Set.Icc (0:ℝ) 1 := majorArcs_subset_Icc N
  have hcontF : Continuous (F N) := by
    unfold F
    exact continuous_finset_sum _ (fun n hn => continuous_const.mul (cont_e_nat n))
  have hcontF1 : Continuous (F1 N) := by
    unfold F1
    exact continuous_finset_sum _ (fun n hn => continuous_const.mul (cont_e_nat n))
  have hcontE : Continuous (fun α : ℝ => e (-(N:ℝ)*α)) := by unfold e; fun_prop
  have hA : MeasureTheory.IntegrableOn (fun α => F N α * F N α * e (-(N:ℝ)*α)) (majorArcs N) :=
    ((hcontF.mul hcontF).mul hcontE).integrableOn_Icc.mono_set hmaj
  have hB : MeasureTheory.IntegrableOn (fun α => F N α * (F N α - F1 N α) * e (-(N:ℝ)*α)) (majorArcs N) :=
    ((hcontF.mul (hcontF.sub hcontF1)).mul hcontE).integrableOn_Icc.mono_set hmaj
  have hC : MeasureTheory.IntegrableOn (fun α => (F N α - F1 N α) * (F N α - F1 N α) * e (-(N:ℝ)*α)) (majorArcs N) :=
    (((hcontF.sub hcontF1).mul (hcontF.sub hcontF1)).mul hcontE).integrableOn_Icc.mono_set hmaj
  have hAB : MeasureTheory.IntegrableOn (fun α => F N α * F N α * e (-(N:ℝ)*α) - 2 * (F N α * (F N α - F1 N α) * e (-(N:ℝ)*α))) (majorArcs N) :=
    hA.sub (hB.const_mul 2)
  rw [show (∫ α in majorArcs N, F1 N α * F1 N α * e (-(N:ℝ)*α))
      = ∫ α in majorArcs N, ((F N α * F N α * e (-(N:ℝ)*α) - 2 * (F N α * (F N α - F1 N α) * e (-(N:ℝ)*α)))
          + (F N α - F1 N α) * (F N α - F1 N α) * e (-(N:ℝ)*α)) from by
    apply MeasureTheory.setIntegral_congr_fun (measurableSet_majorArcs N)
    intro α _
    ring]
  rw [MeasureTheory.integral_add hAB hC, MeasureTheory.integral_sub hA (hB.const_mul 2), MeasureTheory.integral_const_mul]


/-! ## Step 3b: single-arc integral to interval integral -/

/-- **Step 3b**: convert the single-arc integral into an interval integral -/
lemma majorArc_integral_eq_interval (N q a : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ))
    (hq : 1 ≤ q) (ha1 : 1 ≤ a) (haq : a < q) (f : ℝ → ℂ) :
    (∫ α in majorArc N q a, f α)
      = ∫ β in ((a:ℝ)/(q:ℝ) - paramDelta N q)..((a:ℝ)/(q:ℝ) + paramDelta N q), f β := by
  have hP1 := paramP_ge_one N
  have hPpos : (0:ℝ) < paramP N := by linarith
  have h2 : (2:ℝ) ≤ 2 * paramP N * paramP N := by nlinarith
  have h3 : (2:ℝ) ≤ (N:ℝ) := le_trans h2 hN
  have hN1 : 0 < N := by exact_mod_cast (by linarith : (0:ℝ) < (N:ℝ))
  have hq0 : q ≠ 0 := by omega
  have hΔpos : 0 < paramDelta N q := paramDelta_pos N q hN1 (by omega)
  rw [majorArc_eq_Icc N q a hN hq ha1 haq]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by linarith : (a:ℝ)/(q:ℝ) - paramDelta N q ≤ (a:ℝ)/(q:ℝ) + paramDelta N q)]


/-! ## Step 3a: major-arc integral as sum over single arcs -/

/-! ## e plus inverse identity -/

/-- `e(x) + (e x)⁻¹ = 2cos(2πx)` -/
lemma e_plus_inv (x : ℝ) :
    e x + (e x)⁻¹ = ((2 * Real.cos (2 * Real.pi * x)) : ℂ) := by
  apply Complex.ext
  · rw [Complex.add_re, e_re, Complex.inv_re]
    rw [e_re, e_normSq]
    have hR : (2 * ↑(Real.cos (2 * Real.pi * x)) : ℂ).re = 2 * Real.cos (2 * Real.pi * x) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      simp
    rw [hR]
    field_simp
    ring
  · rw [Complex.add_im, e_im, Complex.inv_im]
    rw [e_im, e_normSq]
    have hR : (2 * ↑(Real.cos (2 * Real.pi * x)) : ℂ).im = 0 := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      simp
    rw [hR]
    field_simp
    ring

/-! ## Basic e identities for major-arc analysis -/

/-- `e(-x) = (e x)⁻¹` (key identity; basis of the conjugation property of `v`) -/
lemma e_neg_inv_Ch16 (x : ℝ) : e (-x) = (e x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [e_add]; simp [e])

/-! ## v symmetry: v(-beta) = v(beta) e(-N beta) -/

/-- `v N (−β) = v N β · e(−Nβ)` -/
lemma v_neg_eq (N : ℕ) (β : ℝ) (hβ : β ≠ 0) :
    v N (-β) = v N β * e (-(N:ℝ)*β) := by
  rw [v_explicit N β hβ, v_explicit N (-β) (neg_ne_zero.mpr hβ)]
  have h1 : e ((N:ℝ) * (-β)) = (e ((N:ℝ) * β))⁻¹ := by
    rw [show (N:ℝ) * (-β) = -((N:ℝ)*β) from by ring]
    exact e_neg_inv_Ch16 _
  have h2 : e (-(N:ℝ)*β) = (e ((N:ℝ)*β))⁻¹ := by
    rw [show -(N:ℝ)*β = -((N:ℝ)*β) from by ring]
    exact e_neg_inv_Ch16 _
  rw [h1, h2]
  have hA : e ((N:ℝ)*β) ≠ 0 := by
    intro h
    have h1 := e_norm ((N:ℝ)*β)
    rw [h] at h1
    simp at h1
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  push_cast
  field_simp
  ring

/-- `v N β · v N (−β) = v N β · v N β · e(−Nβ)` (i.e. `|v|² = v²e(−Nβ)`) -/
lemma v_mul_v_neg (N : ℕ) (β : ℝ) (hβ : β ≠ 0) :
    v N β * v N (-β) = v N β * v N β * e (-(N:ℝ)*β) := by
  rw [v_neg_eq N β hβ]
  ring

/-! ## Fourier transforms of interval indicators -/

open scoped RealInnerProductSpace FourierTransform in
/-- `𝓕(1_{[0,N]})(ξ) = v N (−ξ)` -/
lemma fourier_indicator_Icc_eq_v (N : ℕ) (ξ : ℝ) :
    𝓕 (fun t : ℝ => (Set.Icc (0:ℝ) (N:ℝ)).indicator (fun _ => (1:ℂ)) t) ξ = v N (-ξ) := by
  simpa using (v_eq_fourier_indicator N (-ξ)).symm

/-- `1_{[−N,0]}(t) = 1_{[0,N]}(−t)` (as functions) -/
lemma indicator_Icc_neg_eq (N : ℕ) :
    (fun t : ℝ => (Set.Icc (-(N:ℝ)) 0).indicator (fun _ => (1:ℂ)) t)
      = (fun t : ℝ => (Set.Icc (0:ℝ) (N:ℝ)).indicator (fun _ => (1:ℂ)) (-t)) := by
  funext t
  simp only [Set.indicator_apply]
  by_cases h : t ∈ Set.Icc (-(N:ℝ)) 0
  · have h' : -t ∈ Set.Icc (0:ℝ) (N:ℝ) := by
      rw [Set.mem_Icc] at h ⊢; constructor <;> linarith [h.1, h.2]
    rw [if_pos h, if_pos h']
  · have h' : -t ∉ Set.Icc (0:ℝ) (N:ℝ) := by
      intro hh; apply h; rw [Set.mem_Icc] at hh ⊢; constructor <;> linarith [hh.1, hh.2]
    rw [if_neg h, if_neg h']

open scoped RealInnerProductSpace FourierTransform in
/-- `𝓕(1_{[−N,0]})(ξ) = v N ξ` -/
lemma fourier_indicator_Icc_neg_eq_v (N : ℕ) (ξ : ℝ) :
    𝓕 (fun t : ℝ => (Set.Icc (-(N:ℝ)) 0).indicator (fun _ => (1:ℂ)) t) ξ = v N ξ := by
  have hfun : (fun t : ℝ => (Set.Icc (-(N:ℝ)) 0).indicator (fun _ => (1:ℂ)) t)
      = (fun u : ℝ => (Set.Icc (0:ℝ) (N:ℝ)).indicator (fun _ => (1:ℂ)) u) ∘ (LinearIsometryEquiv.neg ℝ) := by
    rw [indicator_Icc_neg_eq]
    funext t
    rfl
  rw [hfun, Real.fourier_comp_linearIsometry]
  rw [fourier_indicator_Icc_eq_v]
  simp


/-! ## Convolution route: Fourier transform of indicator convolution -/

open scoped RealInnerProductSpace FourierTransform in
/-- `v N β · v N (−β) = v²e(−Nβ)` (also holds for β = 0) -/
lemma v_mul_v_neg_all (N : ℕ) (β : ℝ) :
    v N β * v N (-β) = v N β * v N β * e (-(N:ℝ)*β) := by
  rcases eq_or_ne β 0 with h | h
  · subst h
    rw [v_zero, neg_zero, v_zero]
    simp [e]
  · exact v_mul_v_neg N β h

open scoped RealInnerProductSpace FourierTransform Convolution in
/-- `𝓕(f ⋆ g)(ξ) = v²e(−Nξ)` (f = 1_{[0,N]}, g = 1_{[−N,0]}) -/
lemma fourier_convolution_indicators (N : ℕ) (ξ : ℝ) :
    𝓕 ((fun t : ℝ => (Set.Icc (0:ℝ) (N:ℝ)).indicator (fun _ => (1:ℂ)) t)
        ⋆[ContinuousLinearMap.lsmul ℂ ℂ]
        (fun t : ℝ => (Set.Icc (-(N:ℝ)) 0).indicator (fun _ => (1:ℂ)) t)) ξ
      = v N ξ * v N ξ * e (-(N:ℝ)*ξ) := by
  have hfin1 : MeasureTheory.volume (Set.Icc (0:ℝ) (N:ℝ)) ≠ ⊤ := by simp [Real.volume_Icc]
  have hfin2 : MeasureTheory.volume (Set.Icc (-(N:ℝ)) 0) ≠ ⊤ := by simp [Real.volume_Icc]
  have hf : MeasureTheory.Integrable (fun t : ℝ => (Set.Icc (0:ℝ) (N:ℝ)).indicator (fun _ => (1:ℂ)) t) := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
    exact MeasureTheory.integrableOn_const hfin1
  have hg : MeasureTheory.Integrable (fun t : ℝ => (Set.Icc (-(N:ℝ)) 0).indicator (fun _ => (1:ℂ)) t) := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
    exact MeasureTheory.integrableOn_const hfin2
  rw [Real.fourier_smul_convolution_eq hf hg]
  rw [fourier_indicator_Icc_eq_v, fourier_indicator_Icc_neg_eq_v]
  rw [smul_eq_mul, mul_comm (v N (-ξ)) (v N ξ)]
  exact v_mul_v_neg_all N ξ


open scoped RealInnerProductSpace FourierTransform Convolution in
/-- `(f ⋆ g)(0) = N` -/
lemma convolution_indicators_apply_zero (N : ℕ) :
    ((fun t : ℝ => (Set.Icc (0:ℝ) (N:ℝ)).indicator (fun _ => (1:ℂ)) t)
        ⋆[ContinuousLinearMap.lsmul ℂ ℂ]
        (fun t : ℝ => (Set.Icc (-(N:ℝ)) 0).indicator (fun _ => (1:ℂ)) t)) 0 = (N : ℂ) := by
  rw [MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, zero_sub, smul_eq_mul]
  have h1 : ∀ t : ℝ, (Set.Icc (-(N:ℝ)) 0).indicator (fun _ => (1:ℂ)) (-t)
      = (Set.Icc (0:ℝ) (N:ℝ)).indicator (fun _ => (1:ℂ)) t := by
    intro t
    by_cases h : t ∈ Set.Icc (0:ℝ) (N:ℝ)
    · have h' : -t ∈ Set.Icc (-(N:ℝ)) 0 := by
        rw [Set.mem_Icc] at h ⊢; constructor <;> linarith [h.1, h.2]
      rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
    · have h' : -t ∉ Set.Icc (-(N:ℝ)) 0 := by
        intro hh; apply h; rw [Set.mem_Icc] at hh ⊢; constructor <;> linarith [hh.1, hh.2]
      rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
  simp only [h1]
  have hsq : ∀ t : ℝ, (Set.Icc (0:ℝ) (N:ℝ)).indicator (fun _ => (1:ℂ)) t
      * (Set.Icc (0:ℝ) (N:ℝ)).indicator (fun _ => (1:ℂ)) t
      = (Set.Icc (0:ℝ) (N:ℝ)).indicator (fun _ => (1:ℂ)) t := by
    intro t
    by_cases h : t ∈ Set.Icc (0:ℝ) (N:ℝ)
    · rw [Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem h]; simp
  simp only [hsq]
  rw [MeasureTheory.integral_indicator_const]
  all_goals first | exact measurableSet_Icc | simp [Real.volume_Icc]


/-! ## Basic analytic properties of v -/

/-- `v N` is continuous -/
lemma continuous_v (N : ℕ) : Continuous (v N) := by
  unfold v
  have h : Continuous (Function.uncurry (fun (β : ℝ) (t : ℝ) => e (β * t))) := by
    rw [show Function.uncurry (fun (β : ℝ) (t : ℝ) => e (β * t)) = (fun p : ℝ × ℝ => e (p.1 * p.2)) from rfl]
    unfold e
    fun_prop
  have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := MeasureTheory.volume) (a₀ := (0:ℝ)) h
    (s := fun _ : ℝ => (N:ℝ)) continuous_const
  simpa using this

/-- `‖v N β‖ ≤ N` -/
lemma norm_v_le_N (N : ℕ) (β : ℝ) : ‖v N β‖ ≤ (N:ℝ) := by
  unfold v
  have h : ∀ x ∈ Set.uIoc (0:ℝ) (N:ℝ), ‖e (β * x)‖ ≤ 1 := by
    intro x hx
    rw [e_norm]
  calc ‖∫ t in (0:ℝ)..(N:ℝ), e (β * t)‖ ≤ (1:ℝ) * |(N:ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const h
    _ = (N:ℝ) := by rw [sub_zero, abs_of_nonneg (by positivity)]; ring

/-! ## Integrability of v^2 e(-N beta) -/

/-- Core estimate: `‖v N β‖^2 * (1+β^2) ≤ 2N^2 + 2/π^2` -/
lemma v_sq_mul_one_add_sq_le (N : ℕ) (β : ℝ) :
    ‖v N β‖^2 * (1 + β^2) ≤ 2*(N:ℝ)^2 + 2/Real.pi^2 := by
  have hpi2 : (0:ℝ) < Real.pi^2 := by positivity
  have hN : ‖v N β‖^2 ≤ (N:ℝ)^2 := by
    have h := norm_v_le_N N β
    nlinarith [norm_nonneg (v N β)]
  have hnonneg : (0:ℝ) ≤ 1 + β^2 := by positivity
  by_cases hb1 : (1:ℝ) ≤ |β|
  · have h1sq : (1:ℝ) ≤ β^2 := by nlinarith [sq_abs β, abs_nonneg β]
    rcases eq_or_ne β 0 with h0 | h0
    · subst h0; norm_num at hb1
    · have hvb := v_bound N β h0
      have hp : (0:ℝ) < Real.pi * |β| := by positivity
      have hh : (1/(Real.pi * |β|))^2 = 1/(Real.pi^2 * β^2) := by
        rw [div_pow, mul_pow, sq_abs β]
        norm_num
      have hs : ‖v N β‖^2 ≤ 1/(Real.pi^2 * β^2) := by
        calc ‖v N β‖^2 ≤ (1/(Real.pi * |β|))^2 := by
              nlinarith [norm_nonneg (v N β), hvb, hp]
          _ = 1/(Real.pi^2 * β^2) := hh
      have h2 : (1/(Real.pi^2 * β^2)) * (1 + β^2) ≤ 2/Real.pi^2 := by
        have hkey : (1 + β^2) ≤ 2 * β^2 := by nlinarith [h1sq]
        have hp2 : (0:ℝ) < Real.pi^2 * β^2 := by positivity
        calc (1/(Real.pi^2 * β^2)) * (1 + β^2) = (1 + β^2)/(Real.pi^2 * β^2) := by ring
          _ ≤ (2 * β^2)/(Real.pi^2 * β^2) := by
              apply div_le_div_of_nonneg_right hkey (le_of_lt hp2)
          _ = 2/Real.pi^2 := by field_simp
      calc ‖v N β‖^2 * (1 + β^2) ≤ (1/(Real.pi^2 * β^2)) * (1 + β^2) :=
            mul_le_mul_of_nonneg_right hs hnonneg
        _ ≤ 2/Real.pi^2 := h2
        _ ≤ 2*(N:ℝ)^2 + 2/Real.pi^2 := by nlinarith [sq_nonneg (N:ℝ)]
  · push_neg at hb1
    have hb2 : β^2 ≤ 1 := by nlinarith [sq_abs β, abs_nonneg β, hb1]
    have h1p : 1 + β^2 ≤ 2 := by nlinarith
    calc ‖v N β‖^2 * (1 + β^2) ≤ (N:ℝ)^2 * 2 := by
          apply mul_le_mul hN h1p (by positivity) (by positivity)
      _ = 2*(N:ℝ)^2 := by ring
      _ ≤ 2*(N:ℝ)^2 + 2/Real.pi^2 := by
          have : (0:ℝ) ≤ 2/Real.pi^2 := by positivity
          linarith

/-- `v²e(−Nβ)` is integrable -/
lemma integrable_v_sq_e (N : ℕ) :
    MeasureTheory.Integrable (fun β : ℝ => v N β * v N β * e (-(N:ℝ)*β)) := by
  have hcont : Continuous (fun β : ℝ => v N β * v N β * e (-(N:ℝ)*β)) := by
    refine ((continuous_v N).mul (continuous_v N)).mul ?_
    unfold e
    fun_prop
  have hbound : ∀ β : ℝ, ‖v N β * v N β * e (-(N:ℝ)*β)‖
      ≤ (2*(N:ℝ)^2 + 2/Real.pi^2) * (1 + β^2)⁻¹ := by
    intro β
    have hsq : ‖v N β * v N β * e (-(N:ℝ)*β)‖ = ‖v N β‖^2 := by
      rw [mul_assoc, norm_mul, norm_mul, e_norm, mul_one, sq]
    rw [hsq, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0:ℝ) < 1 + β^2)]
    exact v_sq_mul_one_add_sq_le N β
  exact MeasureTheory.Integrable.mono'
    (integrable_inv_one_add_sq.const_mul (2*(N:ℝ)^2 + 2/Real.pi^2))
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

/-! ## tri as an indicator convolution -/

open scoped RealInnerProductSpace FourierTransform Convolution in
/-- `tri N = 1_{[0,N]} ⋆ 1_{[−N,0]}` -/
lemma tri_eq_convolution (N : ℕ) :
    tri N = ((fun t : ℝ => (Set.Icc (0:ℝ) (N:ℝ)).indicator (fun _ => (1:ℂ)) t)
        ⋆[ContinuousLinearMap.lsmul ℂ ℂ]
        (fun t : ℝ => (Set.Icc (-(N:ℝ)) 0).indicator (fun _ => (1:ℂ)) t)) := by
  funext x
  rw [MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hmem : ∀ t : ℝ, (t ∈ Set.Icc (0:ℝ) (N:ℝ) ∧ x - t ∈ Set.Icc (-(N:ℝ)) 0)
      ↔ (t ∈ Set.Icc (max 0 x) (min (N:ℝ) (x + (N:ℝ)))) := by
    intro t
    simp only [Set.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨max_le h1 (by linarith), le_min h2 (by linarith)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨le_trans (le_max_left 0 x) h1, le_trans h2 (min_le_left _ _)⟩, ?_, ?_⟩
      · linarith [le_max_right (0:ℝ) x, h1, min_le_right (N:ℝ) (x + (N:ℝ)), h2]
      · linarith [le_max_right (0:ℝ) x, h1, min_le_right (N:ℝ) (x + (N:ℝ)), h2]
  have hpt : ∀ t : ℝ, (Set.Icc (0:ℝ) (N:ℝ)).indicator (fun _ => (1:ℂ)) t
      * (Set.Icc (-(N:ℝ)) 0).indicator (fun _ => (1:ℂ)) (x - t)
      = (Set.Icc (max 0 x) (min (N:ℝ) (x + (N:ℝ)))).indicator (fun _ => (1:ℂ)) t := by
    intro t
    by_cases h : t ∈ Set.Icc (max 0 x) (min (N:ℝ) (x + (N:ℝ)))
    · obtain ⟨h1, h2⟩ := (hmem t).mpr h
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h, mul_one]
    · rw [Set.indicator_of_notMem h]
      by_cases h2 : t ∈ Set.Icc (0:ℝ) (N:ℝ)
      · have h3 : x - t ∉ Set.Icc (-(N:ℝ)) 0 := fun hh => h ((hmem t).mp ⟨h2, hh⟩)
        simp [Set.indicator_of_mem h2, Set.indicator_of_notMem h3]
      · rw [Set.indicator_of_notMem h2, zero_mul]
  simp only [hpt]
  rw [MeasureTheory.integral_indicator_const]
  · rw [Complex.real_smul, mul_one]
    unfold tri
    congr 1
    have hvol : min (N:ℝ) (x + (N:ℝ)) - max 0 x = (N:ℝ) - |x| := by
      rcases lt_or_ge x 0 with hx | hx
      · rw [min_eq_right (by linarith), max_eq_left (le_of_lt hx), abs_of_neg hx]
        ring
      · rw [min_eq_left (by linarith), max_eq_right hx, abs_of_nonneg hx]
    rw [show MeasureTheory.volume.real (Set.Icc (max 0 x) (min (N:ℝ) (x + (N:ℝ))))
        = (MeasureTheory.volume (Set.Icc (max 0 x) (min (N:ℝ) (x + (N:ℝ))))).toReal from rfl]
    rw [Real.volume_Icc, hvol]
    rcases lt_or_ge ((N:ℝ) - |x|) 0 with h | h
    · rw [ENNReal.ofReal_eq_zero.mpr (le_of_lt h), ENNReal.toReal_zero]
      exact max_eq_left (le_of_lt h)
    · rw [ENNReal.toReal_ofReal h]
      exact max_eq_right h
  · exact measurableSet_Icc


/-! ## Main term: integral of v^2 e(-N beta) equals N (Plancherel) -/

open scoped RealInnerProductSpace FourierTransform Convolution in
/-- **Final goal**: `∫_ℝ v(N,β)² e(−Nβ) dβ = N` -/
theorem integral_v_sq_e_eq (N : ℕ) :
    ∫ β : ℝ, v N β * v N β * e (-(N:ℝ)*β) = (N : ℂ) := by
  have hF : ∀ β : ℝ, 𝓕 (tri N) β = v N β * v N β * e (-(N:ℝ)*β) := by
    intro β
    rw [tri_eq_convolution N]
    exact fourier_convolution_indicators N β
  have hFint : MeasureTheory.Integrable (𝓕 (tri N)) := by
    rw [show 𝓕 (tri N) = fun β => v N β * v N β * e (-(N:ℝ)*β) from funext hF]
    exact integrable_v_sq_e N
  have hinv := (continuous_tri N).fourierInv_fourier_eq (integrable_tri N) hFint
  have hpt : 𝓕⁻ (𝓕 (tri N)) 0 = tri N 0 := by rw [hinv]
  rw [Real.fourierInv_eq'] at hpt
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_smul] at hpt
  rw [tri_zero] at hpt
  rw [show (∫ β : ℝ, v N β * v N β * e (-(N:ℝ)*β)) = ∫ β : ℝ, 𝓕 (tri N) β from by
    rw [funext hF]]
  simpa using hpt


/-- Pointwise bound: `‖v²e‖ ≤ 1/(π²β²)` (β ≠ 0) -/
lemma norm_v_sq_e_le_inv_sq (N : ℕ) (β : ℝ) (hβ : β ≠ 0) :
    ‖v N β * v N β * e (-(N:ℝ)*β)‖ ≤ 1/(Real.pi^2 * β^2) := by
  have hsq : ‖v N β * v N β * e (-(N:ℝ)*β)‖ = ‖v N β‖^2 := by
    rw [mul_assoc, norm_mul, norm_mul, e_norm, mul_one, sq]
  rw [hsq]
  have hb := v_bound N β hβ
  have hp : (0:ℝ) < Real.pi * |β| := by positivity
  have h2 : ‖v N β‖^2 ≤ (1/(Real.pi * |β|))^2 := by
    nlinarith [norm_nonneg (v N β), hb, hp]
  have h3 : (1/(Real.pi * |β|))^2 = 1/(Real.pi^2 * β^2) := by
    rw [div_pow, mul_pow, sq_abs β]
    norm_num
  linarith [h2, h3]


/-- `∫_{β>Δ} 1/(π²β²) = 1/(π²Δ)` -/
lemma integral_Ioi_inv_sq_mul (Δ : ℝ) (hΔ : 0 < Δ) :
    ∫ β in Set.Ioi Δ, 1/(Real.pi^2 * β^2) = 1/(Real.pi^2 * Δ) := by
  have h1 : ∀ β : ℝ, 1/(Real.pi^2 * β^2) = (1/(Real.pi^2)) * (β^2)⁻¹ := by
    intro β
    rw [div_eq_mul_inv, mul_inv_rev, one_div, one_mul, mul_comm]
  simp only [h1]
  rw [MeasureTheory.integral_const_mul]
  have h2 : ∫ β in Set.Ioi Δ, (β^2)⁻¹ = 1/Δ := by
    have hcongr : ∫ β in Set.Ioi Δ, (β^2)⁻¹ = ∫ β in Set.Ioi Δ, β ^ (-2:ℝ) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro β hβ
      have hβ0 : (0:ℝ) < β := lt_trans hΔ hβ
      beta_reduce
      rw [show (-2:ℝ) = -(2:ℝ) by norm_num, Real.rpow_neg (le_of_lt hβ0), Real.rpow_two]
    rw [hcongr, integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hΔ]
    rw [show ((-2:ℝ) + 1) = -1 by norm_num, Real.rpow_neg_one]
    field_simp
  rw [h2]
  field_simp


/-- `1/(π²β²)` is integrable on `Ioi Δ` -/
lemma integrableOn_Ioi_inv_sq_mul (Δ : ℝ) (hΔ : 0 < Δ) :
    MeasureTheory.IntegrableOn (fun β : ℝ => 1/(Real.pi^2 * β^2)) (Set.Ioi Δ) := by
  have h1 : MeasureTheory.IntegrableOn (fun β : ℝ => β ^ (-2:ℝ)) (Set.Ioi Δ) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hΔ
  have h2 : MeasureTheory.IntegrableOn (fun β : ℝ => (1/(Real.pi^2)) * β ^ (-2:ℝ)) (Set.Ioi Δ) :=
    h1.const_mul _
  refine MeasureTheory.IntegrableOn.congr_fun h2 ?_ measurableSet_Ioi
  intro β hβ
  have hβ0 : (0:ℝ) < β := lt_trans hΔ hβ
  beta_reduce
  have h : β ^ (-2:ℝ) = (β^2)⁻¹ := by rw [Real.rpow_neg (le_of_lt hβ0) 2, Real.rpow_two]
  rw [h]
  have hpi : (Real.pi^2 : ℝ) ≠ 0 := by positivity
  have hb2 : (β^2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- Tail bound: `‖∫_{β>Δ} v²e(−Nβ)‖ ≤ 1/(π²Δ)` -/
lemma norm_integral_Ioi_v_sq_e_le (N : ℕ) (Δ : ℝ) (hΔ : 0 < Δ) :
    ‖∫ β in Set.Ioi Δ, v N β * v N β * e (-(N:ℝ)*β)‖ ≤ 1/(Real.pi^2 * Δ) := by
  have hbound : ∀ β ∈ Set.Ioi Δ, ‖v N β * v N β * e (-(N:ℝ)*β)‖ ≤ 1/(Real.pi^2 * β^2) := by
    intro β hβ
    exact norm_v_sq_e_le_inv_sq N β (ne_of_gt (lt_trans hΔ hβ))
  have hint : MeasureTheory.IntegrableOn (fun β : ℝ => v N β * v N β * e (-(N:ℝ)*β)) (Set.Ioi Δ) :=
    (integrable_v_sq_e N).integrableOn
  have hnorm : MeasureTheory.IntegrableOn (fun β : ℝ => ‖v N β * v N β * e (-(N:ℝ)*β)‖) (Set.Ioi Δ) :=
    hint.norm
  calc ‖∫ β in Set.Ioi Δ, v N β * v N β * e (-(N:ℝ)*β)‖
      ≤ ∫ β in Set.Ioi Δ, ‖v N β * v N β * e (-(N:ℝ)*β)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ β in Set.Ioi Δ, 1/(Real.pi^2 * β^2) := by
        apply MeasureTheory.integral_mono_ae hnorm (integrableOn_Ioi_inv_sq_mul Δ hΔ)
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
        exact hbound x hx
    _ = 1/(Real.pi^2 * Δ) := integral_Ioi_inv_sq_mul Δ hΔ
/-- `v²e(−Nβ)` is even -/
lemma v_sq_e_even (N : ℕ) (β : ℝ) :
    v N (-β) * v N (-β) * e (-(N:ℝ)*(-β)) = v N β * v N β * e (-(N:ℝ)*β) := by
  by_cases hβ : β = 0
  · subst hβ; simp
  · have h1 : e (-(N:ℝ)*(-β)) = (e (-(N:ℝ)*β))⁻¹ := by
      rw [show -(N:ℝ)*(-β) = -(-(N:ℝ)*β) from by ring]
      exact e_neg_inv_Ch16 _
    rw [v_neg_eq N β hβ, h1]
    have hne : e (-(N:ℝ)*β) ≠ 0 := by
      intro h
      have := e_norm (-(N:ℝ)*β)
      rw [h] at this
      simp at this
    field_simp

/-- Symmetric tail bound: `‖∫_{β<−Δ} v²e(−Nβ)‖ ≤ 1/(π²Δ)` -/
lemma norm_integral_Iic_neg_v_sq_e_le (N : ℕ) (Δ : ℝ) (hΔ : 0 < Δ) :
    ‖∫ β in Set.Iic (-Δ), v N β * v N β * e (-(N:ℝ)*β)‖ ≤ 1/(Real.pi^2 * Δ) := by
  have hsub : ∫ β in Set.Iic (-Δ), v N β * v N β * e (-(N:ℝ)*β)
      = ∫ β in Set.Ioi Δ, v N β * v N β * e (-(N:ℝ)*β) := by
    rw [← integral_comp_neg_Ioi Δ (fun β : ℝ => v N β * v N β * e (-(N:ℝ)*β))]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact v_sq_e_even N x
  rw [hsub]
  exact norm_integral_Ioi_v_sq_e_le N Δ hΔ

/-! ## B.4 setup: F1 major-arc error term -/

/-- Major-arc error term for `F₁` (cf. `EF` in Ch11) -/
noncomputable def EF1 (N q a : ℕ) (β : ℝ) : ℂ :=
  F1 N ((a:ℝ)/(q:ℝ) + β) - (moebius q : ℂ) / (eulerPhi q : ℂ) * v N β

/-- The `F₁` version of Theorem 11.1 -/
lemma F1_major_arc_expansion (N q a : ℕ) (β : ℝ) :
    F1 N ((a:ℝ)/(q:ℝ) + β) = (moebius q : ℂ) / (eulerPhi q : ℂ) * v N β + EF1 N q a β := by
  unfold EF1
  ring

/-- `EF1 = EF − (F − F₁)` -/
lemma EF1_eq_EF_sub (N q a : ℕ) (β : ℝ) :
    EF1 N q a β = EF N q a β - (F N ((a:ℝ)/(q:ℝ) + β) - F1 N ((a:ℝ)/(q:ℝ) + β)) := by
  unfold EF1
  unfold EF
  ring
/-! ## B.3: major-arc main term with truncation error -/

/-- **B.3 final version**: `‖∫_{−Δ}^{Δ} v²e(−Nβ) − N‖ ≤ 2/(π²Δ)` -/
lemma norm_integral_Icc_v_sq_e_sub_le (N : ℕ) (Δ : ℝ) (hΔ : 0 < Δ) :
    ‖(∫ β in Set.Icc (-Δ) Δ, v N β * v N β * e (-(N:ℝ)*β)) - (N:ℂ)‖
      ≤ 2/(Real.pi^2 * Δ) := by
  have hfint : MeasureTheory.Integrable (fun β : ℝ => v N β * v N β * e (-(N:ℝ)*β)) :=
    integrable_v_sq_e N
  have hcompl : (Set.Iic (-Δ) : Set ℝ)ᶜ = Set.Ioi (-Δ) := by
    ext x
    simp [Set.mem_Iic, Set.mem_Ioi]
  have hunion : Set.Ici (-Δ) = Set.Icc (-Δ) Δ ∪ Set.Ioi Δ := by
    ext x
    simp only [Set.mem_Ici, Set.mem_Icc, Set.mem_Ioi, Set.mem_union]
    constructor
    · intro h
      by_cases hx : x ≤ Δ
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr (by linarith)
    · rintro (⟨h1, h2⟩ | h2)
      · linarith
      · linarith
  have hT : ∫ β : ℝ, v N β * v N β * e (-(N:ℝ)*β)
      = (∫ β in Set.Iic (-Δ), v N β * v N β * e (-(N:ℝ)*β))
        + (∫ β in Set.Ioi (-Δ), v N β * v N β * e (-(N:ℝ)*β)) := by
    rw [eq_comm, ← MeasureTheory.integral_add_compl measurableSet_Iic hfint]
    rw [hcompl]
  have hT2 : ∫ β in Set.Ioi (-Δ), v N β * v N β * e (-(N:ℝ)*β)
      = ∫ β in Set.Ici (-Δ), v N β * v N β * e (-(N:ℝ)*β) := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hS : ∫ β in Set.Ici (-Δ), v N β * v N β * e (-(N:ℝ)*β)
      = (∫ β in Set.Icc (-Δ) Δ, v N β * v N β * e (-(N:ℝ)*β))
        + (∫ β in Set.Ioi Δ, v N β * v N β * e (-(N:ℝ)*β)) := by
    rw [hunion]
    rw [MeasureTheory.setIntegral_union (f := fun β : ℝ => v N β * v N β * e (-(N:ℝ)*β)) ?_ measurableSet_Ioi hfint.integrableOn hfint.integrableOn]
    exact Set.disjoint_left.mpr (fun x hx1 hx2 => absurd hx2 (not_lt.mpr hx1.2))
  have hkey : (∫ β in Set.Icc (-Δ) Δ, v N β * v N β * e (-(N:ℝ)*β))
      = (N:ℂ) - ((∫ β in Set.Iic (-Δ), v N β * v N β * e (-(N:ℝ)*β))
        + (∫ β in Set.Ioi Δ, v N β * v N β * e (-(N:ℝ)*β))) := by
    have hN := integral_v_sq_e_eq N
    rw [← hN, hT, hT2, hS]
    ring
  have hle1 : ‖∫ β in Set.Iic (-Δ), v N β * v N β * e (-(N:ℝ)*β)‖ ≤ 1/(Real.pi^2 * Δ) :=
    norm_integral_Iic_neg_v_sq_e_le N Δ hΔ
  have hle2 : ‖∫ β in Set.Ioi Δ, v N β * v N β * e (-(N:ℝ)*β)‖ ≤ 1/(Real.pi^2 * Δ) :=
    norm_integral_Ioi_v_sq_e_le N Δ hΔ
  set A := ∫ β in Set.Iic (-Δ), v N β * v N β * e (-(N:ℝ)*β) with hA
  set B := ∫ β in Set.Ioi Δ, v N β * v N β * e (-(N:ℝ)*β) with hB
  rw [hkey]
  rw [show (N:ℂ) - (A + B) - (N:ℂ) = -(A + B) from by ring]
  rw [norm_neg]
  calc ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le _ _
    _ ≤ 1/(Real.pi^2 * Δ) + 1/(Real.pi^2 * Δ) := by
        rw [hA, hB]
        exact add_le_add hle1 hle2
    _ = 2/(Real.pi^2 * Δ) := by ring
/-! ## v squared times e identity (Lemma 10.6 foundation) -/

lemma v_sq_e_identity (N : ℕ) (β : ℝ) (hβ : β ≠ 0) :
    v N β * v N β * e (-(N:ℝ)*β) = ((Real.sin (Real.pi * (N:ℝ) * β))^2 / (Real.pi^2 * β^2) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hden : (2 * Real.pi * Complex.I * β : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hI) hβc
  have hA : e ((N:ℝ)*β) ≠ 0 := by
    intro h
    have h1 := e_norm ((N:ℝ)*β)
    rw [h] at h1
    simp at h1
  have hAinv : e (-(N:ℝ)*β) = ((e ((N:ℝ)*β))⁻¹) := by
    have h : -(N:ℝ)*β = -((N:ℝ)*β) := by ring
    rw [h]
    exact e_neg_inv_Ch16 ((N:ℝ)*β)
  have h1 : (e ((N:ℝ)*β) - 1)^2 = e ((N:ℝ)*β) * (e ((N:ℝ)*β) + (e ((N:ℝ)*β))⁻¹ - 2) := by
    field_simp
    ring
  have hcos : e ((N:ℝ)*β) + (e ((N:ℝ)*β))⁻¹ = ((2 * Real.cos (2 * Real.pi * ((N:ℝ) * β))) : ℂ) := e_plus_inv _
  have h2 : 2 * Real.cos (2 * Real.pi * ((N:ℝ) * β)) - 2 = -(4 * (Real.sin (Real.pi * ((N:ℝ) * β)))^2) := by
    rw [show 2 * Real.pi * ((N:ℝ) * β) = 2 * (Real.pi * ((N:ℝ) * β)) from by ring]
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * ((N:ℝ) * β))]
  have h3 : ((-(4 * (Real.sin (Real.pi * ((N:ℝ) * β)))^2) : ℝ) : ℂ) = (4:ℂ) * (-1) * ((Real.sin (Real.pi * ((N:ℝ) * β)) : ℝ) : ℂ)^2 := by
    push_cast
    ring
  rw [v_explicit N β hβ, hAinv]
  field_simp
  rw [show Complex.I ^ 2 = -1 from by rw [pow_two, Complex.I_mul_I]]
  rw [h1, hcos]
  rw [show (2 * ↑(Real.cos (2 * Real.pi * ((N:ℝ) * β))) - 2 : ℂ)
      = ((2 * Real.cos (2 * Real.pi * ((N:ℝ) * β)) - 2 : ℝ) : ℂ) from by push_cast; ring]
  rw [show ((2 * Real.cos (2 * Real.pi * ((N:ℝ) * β)) - 2 : ℝ) : ℂ)
      = ((-(4 * (Real.sin (Real.pi * ((N:ℝ) * β)))^2) : ℝ) : ℂ) from by rw [h2]]
  rw [h3]
  ring



/-! ## Step 3e: single-arc F1^2 integral with phase factor (shift + factorization) -/

lemma F1sq_single_arc (N q a : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ))
    (hq : 1 ≤ q) (ha1 : 1 ≤ a) (haq : a < q) :
    (∫ α in majorArc N q a, F1 N α * F1 N α * e (-(N:ℝ)*α))
      = e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) *
          ∫ β in (-(paramDelta N q))..(paramDelta N q),
            F1 N ((a:ℝ)/(q:ℝ) + β) * F1 N ((a:ℝ)/(q:ℝ) + β) * e (-(N:ℝ)*β) := by
  let f : ℝ → ℂ := fun β => F1 N β * F1 N β * e (-(N:ℝ)*β)
  have h1 : (∫ β in ((a:ℝ)/(q:ℝ) - paramDelta N q)..((a:ℝ)/(q:ℝ) + paramDelta N q), f β)
      = ∫ x in (-(paramDelta N q))..(paramDelta N q), f (x + (a:ℝ)/(q:ℝ)) := by
    have h : (∫ x in (-(paramDelta N q))..(paramDelta N q), f (x + (a:ℝ)/(q:ℝ)))
        = ∫ x in (-(paramDelta N q)) + (a:ℝ)/(q:ℝ)..(paramDelta N q) + (a:ℝ)/(q:ℝ), f x :=
      intervalIntegral.integral_comp_add_right f ((a:ℝ)/(q:ℝ))
    rw [show (-(paramDelta N q)) + (a:ℝ)/(q:ℝ) = (a:ℝ)/(q:ℝ) - paramDelta N q from by ring] at h
    rw [show (paramDelta N q) + (a:ℝ)/(q:ℝ) = (a:ℝ)/(q:ℝ) + paramDelta N q from by ring] at h
    exact h.symm
  have h2 : (∫ x in (-(paramDelta N q))..(paramDelta N q), f (x + (a:ℝ)/(q:ℝ)))
      = ∫ x in (-(paramDelta N q))..(paramDelta N q),
          e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) * (F1 N (x + (a:ℝ)/(q:ℝ)) * F1 N (x + (a:ℝ)/(q:ℝ)) * e (-(N:ℝ)*x)) := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only [f]
    rw [show -(N:ℝ)*(x + (a:ℝ)/(q:ℝ)) = (-(N:ℝ)*((a:ℝ)/(q:ℝ))) + (-(N:ℝ)*x) from by ring]
    rw [show e ((-(N:ℝ)*((a:ℝ)/(q:ℝ))) + (-(N:ℝ)*x)) = e (-(N:ℝ)*((a:ℝ)/(q:ℝ))) * e (-(N:ℝ)*x) from (e_add _ _).symm]
    ring
  have h3 : (∫ x in (-(paramDelta N q))..(paramDelta N q),
        e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) * (F1 N (x + (a:ℝ)/(q:ℝ)) * F1 N (x + (a:ℝ)/(q:ℝ)) * e (-(N:ℝ)*x)))
      = e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) *
          ∫ β in (-(paramDelta N q))..(paramDelta N q),
            F1 N ((a:ℝ)/(q:ℝ) + β) * F1 N ((a:ℝ)/(q:ℝ) + β) * e (-(N:ℝ)*β) := by
    rw [mul_comm (e _), ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  calc (∫ α in majorArc N q a, F1 N α * F1 N α * e (-(N:ℝ)*α))
      = ∫ β in ((a:ℝ)/(q:ℝ) - paramDelta N q)..((a:ℝ)/(q:ℝ) + paramDelta N q), f β := by
          rw [majorArc_integral_eq_interval N q a hN hq ha1 haq]
    _ = ∫ x in (-(paramDelta N q))..(paramDelta N q), f (x + (a:ℝ)/(q:ℝ)) := h1
    _ = ∫ x in (-(paramDelta N q))..(paramDelta N q),
          e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) * (F1 N (x + (a:ℝ)/(q:ℝ)) * F1 N (x + (a:ℝ)/(q:ℝ)) * e (-(N:ℝ)*x)) := h2
    _ = e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) *
          ∫ β in (-(paramDelta N q))..(paramDelta N q),
            F1 N ((a:ℝ)/(q:ℝ) + β) * F1 N ((a:ℝ)/(q:ℝ) + β) * e (-(N:ℝ)*β) := h3


/-! ## Step 3d: single-arc F1^2 integral with phase factor -/



/-! ## Step 3c: F1 expansion on a single arc -/

/-- Phase decomposition: `e((x+y)z) = e(xz)·e(yz)` -/
lemma e_add_mul' (x y z : ℝ) : e ((x + y) * z) = e (x * z) * e (y * z) := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Expansion of F1 on a single arc**: `F1(a/q+β) = Σ_d μ(d) e(ad/q·m)·...` -/
lemma F1_on_single_arc (N q a : ℕ) (β : ℝ) :
    F1 N ((a:ℝ)/(q:ℝ) + β)
      = ∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N),
          (moebius d : ℂ) * (∑ m ∈ Finset.range (N / d + 1),
            (Real.log (m : ℝ) : ℂ) * (e ((a:ℝ)/(q:ℝ) * (d : ℝ) * (m : ℝ)) * e (β * (d : ℝ) * (m : ℝ)))) := by
  rw [F1_moebius_expansion]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  congr 1
  refine Finset.sum_congr rfl (fun m hm => ?_)
  congr 1
  have h1 : ((a:ℝ)/(q:ℝ) + β) * (d : ℝ) * (m : ℝ) = (a:ℝ)/(q:ℝ) * ((d:ℝ) * (m:ℝ)) + β * ((d:ℝ) * (m:ℝ)) := by ring
  rw [h1, ← add_mul]
  simp only [mul_assoc]
  exact e_add_mul' ((a:ℝ)/(q:ℝ)) β ((d:ℝ)*(m:ℝ))


lemma majorArc_integral_decomp (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N:ℝ)) :

    (∫ α in majorArcs N, F1 N α * F1 N α * e (-(N:ℝ)*α))

      = ∑ p ∈ majorArcIndex N, ∫ α in majorArc N p.1 p.2, F1 N α * F1 N α * e (-(N:ℝ)*α) := by

  have hNle : 2 * paramP N * paramP N ≤ (N:ℝ) := le_of_lt hstrict

  rw [majorArcs_eq_biUnion N]

  rw [MeasureTheory.integral_biUnion_finset]

  · -- measurability

    rintro ⟨q, a⟩ hp

    rw [mem_majorArcIndex] at hp

    obtain ⟨h1, h2, h3, h4⟩ := hp

    by_cases h0 : a = 0

    · subst h0

      have hq1 : q = 1 := by

        have hc : Nat.Coprime 0 q := h4

        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_zero_left] at hc

        exact hc

      subst hq1

      rw [majorArc_one_zero N hNle]

      exact measurableSet_Icc.union measurableSet_Icc

    · have h2pos : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr h0

      rw [majorArc_eq_Icc N q a hNle h1 h2pos h3]

      exact measurableSet_Icc

  · -- pairwise disjoint

    intro p hp q hq hpq

    rw [Finset.mem_coe] at hp hq

    rw [mem_majorArcIndex] at hp hq

    obtain ⟨h1, h2, h3, h4⟩ := hp

    obtain ⟨h1', h2', h3', h4'⟩ := hq

    have hP1 : 1 ≤ paramP N := paramP_ge_one N

    have hPpos : (0:ℝ) < paramP N := by linarith

    have hfloor : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le (le_of_lt hPpos)

    have hqP : (p.1:ℝ) ≤ paramP N := by

      have : (p.1:ℝ) ≤ (Nat.floor (paramP N) : ℝ) := by exact_mod_cast h2

      linarith

    have hq'P : (q.1:ℝ) ≤ paramP N := by

      have : (q.1:ℝ) ≤ (Nat.floor (paramP N) : ℝ) := by exact_mod_cast h2'

      linarith

    have hne : (p.1, p.2) ≠ (q.1, q.2) := by

      intro h

      exact hpq (by rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q)]; exact h)

    exact majorArc_disjoint N p.1 p.2 q.1 q.2 hstrict h1 h1' hqP hq'P h3 h3' h4 h4' hne

  · -- integrability

    intro p hp

    have hcont : Continuous (fun α : ℝ => F1 N α * F1 N α * e (-(N:ℝ)*α)) := by unfold F1 e; fun_prop

    have hsub : majorArc N p.1 p.2 ⊆ Set.Icc (0:ℝ) 1 := fun x hx => ⟨hx.1, hx.2.1⟩

    have hint : MeasureTheory.IntegrableOn (fun α : ℝ => F1 N α * F1 N α * e (-(N:ℝ)*α)) (Set.Icc (0:ℝ) 1) :=

      hcont.integrableOn_Icc

    exact hint.mono_set hsub




end
