import Goldbach.Definitions
import Goldbach.Chapter5_WeightedSubstitution

/-!
# Chapter 6: The Main-Term Identity

`R(N) = 2I/L − C/L² + E₂`, with the coefficient cancellation `2 − 1 = 1`.

Theorem 6.1 (paper §6.1): substituting `S₀ = F/L + E_S` (Lemma 5.4) into
`R = ∫ S₀² e(−Nα)` and expanding, one obtains exactly
`R = C/L² + (2/L)∫F·E_S·e + E₂`; since `E_S = S₀ − F/L`,
`∫F·E_S·e = I − C/L`, hence `R = 2I/L − C/L² + E₂`.

The integral over `[0,1]` is introduced abstractly below; its linearity is
deferred to the analytic layer (instantiated later by the Lebesgue integral).
-/

open scoped BigOperators
open Complex
open Classical

noncomputable section

/-- Additivity of the interval integral (requires integrability). -/
theorem integral01_add (f g : ℝ → ℂ) (hf : IntervalIntegrable f MeasureTheory.volume 0 1) (hg : IntervalIntegrable g MeasureTheory.volume 0 1) :
    integral01 (fun x => f x + g x) = integral01 f + integral01 g := by
  unfold integral01
  exact intervalIntegral.integral_add hf hg

/-- ℂ-homogeneity of the integral (integral_smul of the interval integral, no integrability needed). -/
theorem integral01_smul (c : ℂ) (f : ℝ → ℂ) :
    integral01 (fun x => c * f x) = c * integral01 f := by
  unfold integral01
  exact intervalIntegral.integral_smul c f

/-- Subtraction form of the interval integral's linearity. -/
theorem integral01_sub (f g : ℝ → ℂ) (hf : IntervalIntegrable f MeasureTheory.volume 0 1) (hg : IntervalIntegrable g MeasureTheory.volume 0 1) :
    integral01 (fun x => f x - g x) = integral01 f - integral01 g := by
  unfold integral01
  exact intervalIntegral.integral_sub hf hg


/-- The integral of the zero function is 0. -/
lemma continuous_e_term (c : ℝ) : Continuous (fun α : ℝ => e (c * α)) := by
  unfold e
  fun_prop

lemma continuous_e_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    Continuous (fun α : ℝ => ∑ i ∈ s, e (c i * α)) := by
  exact continuous_finset_sum s (fun i hi => continuous_e_term (c i))

lemma continuous_e_term_z (c : ℤ) : Continuous (fun α : ℝ => e (c * α)) := by
  have hz : (fun α : ℝ => e (c * α)) = (fun α : ℝ => e ((c : ℝ) * α)) := by
    funext α
    congr 1
  rw [hz]
  exact continuous_e_term (c : ℝ)

lemma continuous_const_mul_e_z (a : ℂ) (c : ℤ) : Continuous (fun α : ℝ => a * e (c * α)) := by
  have hz : (fun α : ℝ => a * e (c * α)) = (fun α : ℝ => a * e ((c : ℝ) * α)) := by
    funext α
    congr 1
  rw [hz]
  exact continuous_const.mul (continuous_e_term (c : ℝ))

lemma continuous_e_term' (c : ℝ) : Continuous (fun α : ℝ => e (α * c)) := by
  simpa [mul_comm] using continuous_e_term c

lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume 0 1 := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro hf
    simp
  · intro a s ha ih
    intro hf
    have hfa : IntervalIntegrable (f a) MeasureTheory.volume 0 1 := hf a (Finset.mem_insert_self a s)
    have hfs : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume 0 1 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using IntervalIntegrable.add hfa hfs

lemma intervalIntegrable_sum_mul {ι : Type*} (s : Finset ι) (a : ι → ℂ) (c : ι → ℝ) :
    IntervalIntegrable (fun α : ℝ => ∑ i ∈ s, a i * e (c i * α)) MeasureTheory.volume 0 1 := by
  exact (continuous_finset_sum s (fun i hi => (continuous_const.mul (continuous_e_term (c i))))).intervalIntegrable 0 1

lemma continuous_F (N : ℕ) : Continuous (fun α : ℝ => F N α) := by
  unfold F
  refine continuous_finset_sum _ (fun n hn => (continuous_const.mul (continuous_e_term' (n : ℝ))))

lemma continuous_S0 (N : ℕ) : Continuous (fun α : ℝ => S0 N α) := by
  unfold S0
  refine continuous_finset_sum _ (fun p hp => continuous_e_term' (p : ℝ))

lemma continuous_E1 (N : ℕ) : Continuous (fun α : ℝ => E1 N α) := by
  unfold E1
  refine continuous_finset_sum _ (fun p hp => (continuous_const.mul (continuous_e_term' (p : ℝ))))

lemma continuous_E2 (N : ℕ) : Continuous (fun α : ℝ => E2 N α) := by
  unfold E2
  exact continuous_const.mul (continuous_finset_sum _ (fun n hn => (continuous_const.mul (continuous_e_term' (n : ℝ)))))

lemma continuous_ES (N : ℕ) : Continuous (fun α : ℝ => ES N α) := by
  unfold ES
  exact (continuous_E1 N).sub (continuous_E2 N)

lemma intervalIntegrable_e_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    IntervalIntegrable (fun α : ℝ => ∑ i ∈ s, e (c i * α)) MeasureTheory.volume 0 1 := by
  exact (continuous_e_sum s c).intervalIntegrable 0 1

theorem integral01_zero : integral01 (fun _ => (0 : ℂ)) = 0 := by
  unfold integral01
  simp

/-- Finite-sum linearity: ∫ (∑ f i) = ∑ ∫ f i (requires integrability of each term, by induction on integral01_add). -/
theorem integral01_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    integral01 (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, integral01 (f i) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro hf
    simp [integral01_zero]
  · intro a s ha ih
    intro hf
    have hf_a : IntervalIntegrable (f a) MeasureTheory.volume 0 1 := hf a (Finset.mem_insert_self a s)
    have hf_rest : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih hf_rest
    have hf_sum : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume 0 1 := intervalIntegrable_finset_sum s f hf_rest
    simp [Finset.sum_insert ha, integral01_add (f a) (fun x => ∑ i ∈ s, f i x) hf_a hf_sum, ih']

/-- The phase `e(−Nα)`. -/
def phase (N : ℕ) (α : ℝ) : ℂ := e (-(N : ℝ) * α)

lemma continuous_phase (N : ℕ) : Continuous (fun α : ℝ => phase N α) := by
  unfold phase
  exact continuous_e_term (-(N : ℝ))

/-- `I = ∫ F·S₀·e(−Nα)` (Definition 6.1). -/
def mainI (N : ℕ) : ℂ := integral01 (fun α => F N α * S0 N α * phase N α)

/-- `C = ∫ F²·e(−Nα)` (Definition 6.1). -/
def C (N : ℕ) : ℂ := integral01 (fun α => F N α * F N α * phase N α)

/-- `E₂ = ∫ E_S²·e(−Nα)` (Definition 6.1). -/
def E2int (N : ℕ) : ℂ := integral01 (fun α => ES N α * ES N α * phase N α)



/-- `R = ∫ S₀²·e(−Nα)` (the circle-method form of the representation count). -/
def Rint (N : ℕ) : ℂ := integral01 (fun α => S0 N α * S0 N α * phase N α)

/-- The cross term `∫ F·E_S·e(−Nα)`. -/
def crossTerm (N : ℕ) : ℂ := integral01 (fun α => F N α * ES N α * phase N α)

/-- Circle-method identity (Proposition 4.1, (4.1)): the representation count equals `∫₀¹ S₀² e(−Nα)`.
    Proof (paper §4): expand `S₀² = Σ_{p,q} e((p+q)α)`, integrate term by term, and use
    orthogonality `∫ e(kα) = 1_{k=0}` to select `p + q = N`. -/
theorem goldbachReps_eq_Rint (N : ℕ) : (goldbachReps N : ℂ) = Rint N := by
  unfold Rint S0 phase
  let s := (Finset.range (N + 1)).filter (fun p => p.Prime)
  have hfun : (fun α => (∑ p ∈ s, e (α * (p : ℝ))) * (∑ q ∈ s, e (α * (q : ℝ))) * e (-(N : ℝ) * α)) =
      (fun α => ∑ p ∈ s, ∑ q ∈ s, e (((p + q : ℕ) - N : ℤ) * α)) := by
    funext α
    calc (∑ p ∈ s, e (α * (p : ℝ))) * (∑ q ∈ s, e (α * (q : ℝ))) * e (-(N : ℝ) * α)
        = (∑ p ∈ s, ∑ q ∈ s, e (α * (p : ℝ)) * e (α * (q : ℝ))) * e (-(N : ℝ) * α) := by
            rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        _ = ∑ p ∈ s, (∑ q ∈ s, e (α * (p : ℝ)) * e (α * (q : ℝ))) * e (-(N : ℝ) * α) := by
            rw [Finset.sum_mul]
        _ = ∑ p ∈ s, ∑ q ∈ s, e (((p + q : ℕ) - N : ℤ) * α) := by
            apply Finset.sum_congr rfl; intro p hp
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro q hq
            rw [e_add, e_add]; congr 1; push_cast; ring
  rw [hfun]
  rw [integral01_sum s _ (fun p hp => intervalIntegrable_e_sum s (fun q => (((p + q : ℕ) - N : ℤ) : ℝ)))]
  rw [Finset.sum_congr rfl (fun p hp => integral01_sum s (fun q => fun α => e (((p + q : ℕ) - N : ℤ) * α)) (fun q hq => (continuous_e_term_z ((p + q : ℕ) - N : ℤ)).intervalIntegrable 0 1))]
  have hortho : ∀ p q, integral01 (fun α => e (((p + q : ℕ) - N : ℤ) * α)) = (if (p + q : ℕ) = N then (1 : ℂ) else 0) := by
    intro p q
    rw [integral01_orthogonality]
    by_cases hk : ((p + q : ℕ) - N : ℤ) = 0
    · rw [if_pos hk]
      by_cases h : (p + q : ℕ) = N
      · rw [if_pos h]
      · exfalso; exact h (by omega)
    · rw [if_neg hk]
      by_cases h : (p + q : ℕ) = N
      · exfalso; exact hk (by omega)
      · rw [if_neg h]
  simp_rw [hortho]
  have hq : ∀ p, p ∈ s → (∑ q ∈ s, (if (p + q : ℕ) = N then (1 : ℂ) else 0)) = (if (N - p) ∈ s then (1 : ℂ) else 0) := by
    intro p hp
    have hp_le_N : p ≤ N := by
      have hlt : p < N + 1 := (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
      omega
    have hcond : ∀ q, (if (p + q : ℕ) = N then (1 : ℂ) else 0) = (if (N - p) = q then (1 : ℂ) else 0) := by
      intro q
      by_cases h : (p + q : ℕ) = N
      · simp [show N - p = q from by omega, h]
      · simp [show N - p ≠ q from by omega, h]
    simp_rw [hcond]
    exact (Finset.sum_ite_eq s (N - p) (fun _ => (1 : ℂ)))
  have hsum2 : (∑ p ∈ s, ∑ q ∈ s, (if (p + q : ℕ) = N then (1 : ℂ) else 0)) = (∑ p ∈ s, (if (N - p) ∈ s then (1 : ℂ) else 0)) := by
    refine Finset.sum_congr rfl ?_
    intro p hp
    exact (hq p hp)

  rw [hsum2]
  have hcount : (∑ p ∈ s, (if (N - p) ∈ s then (1 : ℂ) else 0)) = ((s.filter (fun p => (N - p) ∈ s)).card : ℂ) := by
    simp [Finset.sum_boole]
  rw [hcount]
  unfold goldbachReps
  exact_mod_cast (by
    apply congrArg Finset.card
    apply Finset.ext
    intro p
    simp [s, and_assoc])


/-- General convolution integral: ∫ (Σ a_m e(mα))(Σ a_n e(nα))e(−Nα) = Σ_{m+n=N} a_m a_n. -/
theorem convolution_integral (N : ℕ) (a : ℕ → ℂ) :
    integral01 (fun α => (∑ m ∈ Finset.range (N+1), a m * e (α * (m:ℝ))) * (∑ n ∈ Finset.range (N+1), a n * e (α * (n:ℝ))) * e (-(N:ℝ)*α)) =
    ∑ m ∈ Finset.range (N+1), ∑ n ∈ Finset.range (N+1), (if m + n = N then a m * a n else 0) := by
  let s := Finset.range (N + 1)
  have hfun : (fun α => (∑ m ∈ s, a m * e (α * (m:ℝ))) * (∑ n ∈ s, a n * e (α * (n:ℝ))) * e (-(N:ℝ)*α)) =
      (fun α => ∑ m ∈ s, ∑ n ∈ s, a m * a n * e (((m+n:ℕ)-N:ℤ)*α)) := by
    funext α
    calc (∑ m ∈ s, a m * e (α*(m:ℝ))) * (∑ n ∈ s, a n * e (α*(n:ℝ))) * e (-(N:ℝ)*α)
        = (∑ m ∈ s, ∑ n ∈ s, (a m * e (α*(m:ℝ))) * (a n * e (α*(n:ℝ)))) * e (-(N:ℝ)*α) := by
            rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        _ = ∑ m ∈ s, (∑ n ∈ s, (a m * e (α*(m:ℝ))) * (a n * e (α*(n:ℝ)))) * e (-(N:ℝ)*α) := by
            rw [Finset.sum_mul]
        _ = ∑ m ∈ s, ∑ n ∈ s, a m * a n * e (((m+n:ℕ)-N:ℤ)*α) := by
            apply Finset.sum_congr rfl; intro m hm
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro n hn
            calc (a m * e (α*(m:ℝ))) * (a n * e (α*(n:ℝ))) * e (-(N:ℝ)*α)
                = a m * a n * (e (α*(m:ℝ)) * e (α*(n:ℝ)) * e (-(N:ℝ)*α)) := by ring_nf
                _ = a m * a n * e (((m+n:ℕ)-N:ℤ)*α) := by
                    rw [e_add, e_add]
                    congr 1
                    push_cast
                    ring_nf
  rw [hfun]
  rw [integral01_sum s _ (fun m hm => intervalIntegrable_sum_mul s (fun n => a m * a n) (fun n => (((m + n : ℕ) - N : ℤ) : ℝ)))]
  rw [Finset.sum_congr rfl (fun m hm => integral01_sum s (fun n => fun α => a m * a n * e (((m + n : ℕ) - N : ℤ) * α)) (fun n hn => (continuous_const_mul_e_z (a m * a n) ((m + n : ℕ) - N : ℤ)).intervalIntegrable 0 1))]
  have hortho : ∀ m n, integral01 (fun α => a m * a n * e (((m+n:ℕ)-N:ℤ)*α)) = (if m + n = N then a m * a n else 0) := by
    intro m n
    rw [integral01_smul]
    rw [integral01_orthogonality]
    by_cases hk : ((m + n : ℕ) - N : ℤ) = 0
    · rw [if_pos hk]
      by_cases h : (m + n : ℕ) = N
      · rw [if_pos h]; simp
      · exfalso; exact h (by omega)
    · rw [if_neg hk]
      by_cases h : (m + n : ℕ) = N
      · exfalso; exact hk (by omega)
      · rw [if_neg h]; simp
  simp_rw [hortho]
  dsimp [s]

/-- Prop 4.2: C(N) = Σ_{m+n=N} Λ(m)Λ(n). -/
theorem C_eq_convolution (N : ℕ) :
    C N = ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
      (if m + n = N then (vonMangoldt m : ℂ) * (vonMangoldt n : ℂ) else 0) := by
  unfold C phase F
  exact convolution_integral N (fun n => (vonMangoldt n : ℂ))

/-- Two-coefficient convolution integral. -/
theorem convolution_integral_two (N : ℕ) (a b : ℕ → ℂ) :
    integral01 (fun α => (∑ m ∈ Finset.range (N+1), a m * e (α * (m:ℝ))) * (∑ n ∈ Finset.range (N+1), b n * e (α * (n:ℝ))) * e (-(N:ℝ)*α)) =
    ∑ m ∈ Finset.range (N+1), ∑ n ∈ Finset.range (N+1), (if m + n = N then a m * b n else 0) := by
  let s := Finset.range (N + 1)
  have hfun : (fun α => (∑ m ∈ s, a m * e (α * (m:ℝ))) * (∑ n ∈ s, b n * e (α * (n:ℝ))) * e (-(N:ℝ)*α)) =
      (fun α => ∑ m ∈ s, ∑ n ∈ s, a m * b n * e (((m+n:ℕ)-N:ℤ)*α)) := by
    funext α
    calc (∑ m ∈ s, a m * e (α*(m:ℝ))) * (∑ n ∈ s, b n * e (α*(n:ℝ))) * e (-(N:ℝ)*α)
        = (∑ m ∈ s, ∑ n ∈ s, (a m * e (α*(m:ℝ))) * (b n * e (α*(n:ℝ)))) * e (-(N:ℝ)*α) := by
            rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        _ = ∑ m ∈ s, (∑ n ∈ s, (a m * e (α*(m:ℝ))) * (b n * e (α*(n:ℝ)))) * e (-(N:ℝ)*α) := by
            rw [Finset.sum_mul]
        _ = ∑ m ∈ s, ∑ n ∈ s, a m * b n * e (((m+n:ℕ)-N:ℤ)*α) := by
            apply Finset.sum_congr rfl; intro m hm
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro n hn
            calc (a m * e (α*(m:ℝ))) * (b n * e (α*(n:ℝ))) * e (-(N:ℝ)*α)
                = a m * b n * (e (α*(m:ℝ)) * e (α*(n:ℝ)) * e (-(N:ℝ)*α)) := by ring_nf
                _ = a m * b n * e (((m+n:ℕ)-N:ℤ)*α) := by
                    rw [e_add, e_add]
                    congr 1
                    push_cast
                    ring_nf
  rw [hfun]
  rw [integral01_sum s _ (fun m hm => intervalIntegrable_sum_mul s (fun n => a m * b n) (fun n => (((m + n : ℕ) - N : ℤ) : ℝ)))]
  rw [Finset.sum_congr rfl (fun m hm => integral01_sum s (fun n => fun α => a m * b n * e (((m + n : ℕ) - N : ℤ) * α)) (fun n hn => (continuous_const_mul_e_z (a m * b n) ((m + n : ℕ) - N : ℤ)).intervalIntegrable 0 1))]
  have hortho : ∀ m n, integral01 (fun α => a m * b n * e (((m+n:ℕ)-N:ℤ)*α)) = (if m + n = N then a m * b n else 0) := by
    intro m n
    rw [integral01_smul]
    rw [integral01_orthogonality]
    by_cases hk : ((m + n : ℕ) - N : ℤ) = 0
    · rw [if_pos hk]
      by_cases h : (m + n : ℕ) = N
      · rw [if_pos h]; simp
      · exfalso; exact h (by omega)
    · rw [if_neg hk]
      by_cases h : (m + n : ℕ) = N
      · exfalso; exact hk (by omega)
      · rw [if_neg h]; simp
  simp_rw [hortho]
  dsimp [s]

/-- Prop 4.2: I = Σ_{p+n=N} Λ(n) (p prime). -/
theorem mainI_eq (N : ℕ) :
    mainI N = ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
      (if m + n = N then (vonMangoldt m : ℂ) * (if n.Prime then (1 : ℂ) else 0) else 0) := by
  have hS0 : ∀ α, S0 N α = ∑ n ∈ Finset.range (N + 1), (if n.Prime then (1 : ℂ) else 0) * e (α * (n : ℝ)) := by
    intro α
    unfold S0
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : n.Prime
    · simp [h]
    · simp [h]
  unfold mainI phase F
  have hmain : integral01 (fun α => (∑ m ∈ Finset.range (N + 1), (vonMangoldt m : ℂ) * e (α * (m : ℝ))) * S0 N α * e (-(N : ℝ) * α)) =
      integral01 (fun α => (∑ m ∈ Finset.range (N + 1), (vonMangoldt m : ℂ) * e (α * (m : ℝ))) * (∑ n ∈ Finset.range (N + 1), (if n.Prime then (1 : ℂ) else 0) * e (α * (n : ℝ))) * e (-(N : ℝ) * α)) := by
    congr 1
    funext α
    rw [hS0 α]
  rw [hmain]
  exact convolution_integral_two N (fun m => (vonMangoldt m : ℂ)) (fun n => (if n.Prime then (1 : ℂ) else 0))

/-- Main-term identity (Theorem 6.1, (6.2)): `R(N) = 2I/L − C(N)/L² + E₂`. -/
theorem main_term_identity (N : ℕ) (hN : 1 < N) :
    (goldbachReps N : ℂ) = (2 : ℂ) * mainI N / (logN N : ℂ) - C N / ((logN N : ℂ) ^ 2) + E2int N := by
  rw [goldbachReps_eq_Rint N]
  have hS0 : ∀ α, S0 N α = F N α / (logN N : ℂ) + ES N α :=
    fun α => weight_decomposition_identity N α hN
  -- R = ∫ S₀² e⁻ = ∫ (F/L + E_S)² e⁻ = ∫ (F²/L² + 2 F E_S /L + E_S²) e⁻
  --   = C/L² + (2/L) ∫ F E_S e⁻ + E₂   (linearity)
  have hR : Rint N = C N / ((logN N : ℂ) ^ 2) + (2 : ℂ) * crossTerm N / (logN N : ℂ) + E2int N := by
    unfold Rint C E2int crossTerm
    have hS0 : ∀ α, S0 N α = F N α / (logN N : ℂ) + ES N α := fun α => weight_decomposition_identity N α hN
    have hfun1 : (fun α => S0 N α * S0 N α * phase N α) =
        (fun α => (F N α / (logN N : ℂ) + ES N α) * (F N α / (logN N : ℂ) + ES N α) * phase N α) := by
      funext α
      rw [hS0 α]
    rw [hfun1]
    have hexpand : (fun α => (F N α / (logN N : ℂ) + ES N α) * (F N α / (logN N : ℂ) + ES N α) * phase N α) =
        (fun α => (1 / (logN N : ℂ)^2) * (F N α * F N α * phase N α)
          + (2 / (logN N : ℂ)) * (F N α * ES N α * phase N α)
          + (ES N α * ES N α * phase N α)) := by
      funext α
      ring_nf
    rw [hexpand]
    have hc1 : Continuous (fun α => (1 / (logN N : ℂ)^2) * (F N α * F N α * phase N α)) :=
      (((continuous_F N).mul (continuous_F N)).mul (continuous_phase N)).const_mul (1 / (logN N : ℂ)^2)
    have hc2 : Continuous (fun α => (2 / (logN N : ℂ)) * (F N α * ES N α * phase N α)) :=
      (((continuous_F N).mul (continuous_ES N)).mul (continuous_phase N)).const_mul (2 / (logN N : ℂ))
    have hc3 : Continuous (fun α => ES N α * ES N α * phase N α) :=
      ((continuous_ES N).mul (continuous_ES N)).mul (continuous_phase N)
    have hc23 : Continuous (fun α => (2 / (logN N : ℂ)) * (F N α * ES N α * phase N α) + (ES N α * ES N α * phase N α)) :=
      hc2.add hc3
    have hc12 : Continuous (fun α => (1 / (logN N : ℂ)^2) * (F N α * F N α * phase N α) + (2 / (logN N : ℂ)) * (F N α * ES N α * phase N α)) := hc1.add hc2
    have hadd1 := integral01_add (fun α => (1 / (logN N : ℂ)^2) * (F N α * F N α * phase N α) + (2 / (logN N : ℂ)) * (F N α * ES N α * phase N α)) (fun α => ES N α * ES N α * phase N α) (hc12.intervalIntegrable 0 1) (hc3.intervalIntegrable 0 1)
    have hadd2 := integral01_add (fun α => (1 / (logN N : ℂ)^2) * (F N α * F N α * phase N α)) (fun α => (2 / (logN N : ℂ)) * (F N α * ES N α * phase N α)) (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)
    rw [hadd1]
    rw [hadd2]
    rw [integral01_smul]
    rw [integral01_smul]
    ring
  -- ∫ F E_S e⁻ = ∫ F (S₀ − F/L) e⁻ = I − C/L
  have hCross : crossTerm N = mainI N - C N / (logN N : ℂ) := by
    unfold crossTerm mainI C
    have hES : ∀ α, ES N α = S0 N α - F N α / (logN N : ℂ) := by
      intro α
      have h := weight_decomposition_identity N α hN
      have h' : S0 N α = ES N α + F N α / (logN N : ℂ) := by rw [h]; ring
      exact (sub_eq_iff_eq_add.mpr h').symm
    have hfun : (fun α => F N α * ES N α * phase N α) =
        (fun α => F N α * (S0 N α - F N α / (logN N : ℂ)) * phase N α) := by
      funext α
      rw [hES α]
    rw [hfun]
    have hdistrib : (fun α => F N α * (S0 N α - F N α / (logN N : ℂ)) * phase N α) =
        (fun α => F N α * S0 N α * phase N α - F N α * (F N α / (logN N : ℂ)) * phase N α) := by
      funext α
      ring
    rw [hdistrib]
    have hc4 : Continuous (fun α => F N α * S0 N α * phase N α) :=
      ((continuous_F N).mul (continuous_S0 N)).mul (continuous_phase N)
    have hc5 : Continuous (fun α => F N α * (F N α / (logN N : ℂ)) * phase N α) := by
      exact ((continuous_F N).mul ((continuous_F N).div_const (logN N : ℂ))).mul (continuous_phase N)
    rw [integral01_sub (fun α => F N α * S0 N α * phase N α) (fun α => F N α * (F N α / (logN N : ℂ)) * phase N α) (hc4.intervalIntegrable 0 1) (hc5.intervalIntegrable 0 1)]
    have hsecond : integral01 (fun α => F N α * (F N α / (logN N : ℂ)) * phase N α) = C N / (logN N : ℂ) := by
      unfold C
      have hfun2 : (fun α => F N α * (F N α / (logN N : ℂ)) * phase N α) =
          (fun α => (1 / (logN N : ℂ)) * (F N α * F N α * phase N α)) := by
        funext α
        ring
      rw [hfun2]
      rw [integral01_smul]
      ring
    rw [hsecond]
    rfl
  rw [hR, hCross]
  ring

/-- The minor-arc contribution `V_m = R − (major-arc main term)` (the residual; its analytic bound is Chapter 14). -/
def minorArcContribution (N : ℕ) : ℂ :=
  Rint N - ((2 : ℂ) * mainI N / (logN N : ℂ) - C N / ((logN N : ℂ) ^ 2) + E2int N)

/-- Theorem 6.3 (arc decomposition): `R = (major-arc main term) + (minor-arc contribution)`. -/
theorem arc_decomposition (N : ℕ) :
    Rint N = (2 : ℂ) * mainI N / (logN N : ℂ) - C N / ((logN N : ℂ) ^ 2) + E2int N + minorArcContribution N := by
  unfold minorArcContribution
  ring

/-- Corollary 6.4: `R(N) = 2I/L − C/L² + E₂ + V_m` (main term plus minor arcs). -/
theorem main_term_plus_minor_arcs (N : ℕ) :
    (goldbachReps N : ℂ) = (2 : ℂ) * mainI N / (logN N : ℂ) - C N / ((logN N : ℂ) ^ 2) + E2int N + minorArcContribution N := by
  rw [goldbachReps_eq_Rint N]
  exact arc_decomposition N

end
