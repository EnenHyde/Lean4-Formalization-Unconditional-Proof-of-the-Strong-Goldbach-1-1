import Goldbach.Definitions
import Goldbach.Chapter5_WeightedSubstitution
import Goldbach.Chapter8_CharacterDecomposition
import Goldbach.Literature
import Goldbach.Chapter7_MajorArcs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Chapter 14: Minor Arcs: The Vaughan Decomposition

Objects of Chapter 14: the minor-arc integrals V_m, C_m (Definition 14.1),
the Moebius decomposition (Lemma 14.3, Corollary 14.4), the Vaughan parameters
U, V (Definition 14.5), the explicit forms of Lambda1, Lambda2, Lambda3
(Definition 14.6), the Vaughan identity (Theorem 14.7), the six-component
decomposition (Theorem 14.9) and the nine-component decomposition (Remark 14.9a),
and the prefix sum of Lambda3 (Lemma 14.10, Corollary 14.11).
-/

open scoped BigOperators

noncomputable section

/-! ## Vaughan parameters -/

/-- The Vaughan parameter `U = √P = e^{L^{1/4}/2}` (Definition 14.5), so that `U·V = P`. -/
def vaughanU (N : ℕ) : ℝ := Real.sqrt (arcCutoff N)

/-- `vaughanU N ≥ 0`. -/
lemma vaughanU_nonneg (N : ℕ) : 0 ≤ vaughanU N := Real.sqrt_nonneg _

/-- `vaughanU N > 0` (since `arcCutoff N = e^{L^{1/4}} > 0`). -/
lemma vaughanU_pos (N : ℕ) : 0 < vaughanU N := by
  unfold vaughanU
  apply Real.sqrt_pos.mpr
  unfold arcCutoff
  exact Real.exp_pos _

/-- The Vaughan parameter `V = √P = e^{L^{1/4}/2}` (Definition 14.5). -/
def vaughanV (N : ℕ) : ℝ := Real.sqrt (arcCutoff N)

/-- `vaughanV N ≥ 0`. -/
lemma vaughanV_nonneg (N : ℕ) : 0 ≤ vaughanV N := Real.sqrt_nonneg _

/-- `vaughanV N > 0`. -/
lemma vaughanV_pos (N : ℕ) : 0 < vaughanV N := by
  unfold vaughanV
  apply Real.sqrt_pos.mpr
  unfold arcCutoff
  exact Real.exp_pos _

/-- `M₁(U) = ∑_{d≤U} μ(d)/d` (Lemma 14.10). -/
def M1U (U : ℝ) : ℝ :=
  ∑ d ∈ (Finset.range (⌈U⌉₊ + 1)).filter (fun d => 0 < d), moebius d / (d : ℝ)

/-! ## Explicit forms of Lambda1, Lambda2, Lambda3 (Definition 14.6) -/

/-- `Λ₁(n) = ∑_{d | n, d ≤ U} μ(d) log(n/d)` (Definition 14.6, (14.5)). -/
def vaughanLambda1 (N : ℕ) (n : ℕ) : ℝ :=
  ∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ vaughanU N),
    moebius d * Real.log ((n / d : ℕ) : ℝ)

/-- Crude pointwise bound: `|Λ₁(n)| ≤ τ(n)·log n` (from the Möbius decomposition). -/
lemma abs_vaughanLambda1_le (N n : ℕ) :
    |vaughanLambda1 N n| ≤ (n.divisors.card : ℝ) * Real.log n := by
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0; simp [vaughanLambda1]
  have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hnpos)
  unfold vaughanLambda1
  calc |∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ vaughanU N),
        moebius d * Real.log ((n / d : ℕ) : ℝ)|
      ≤ ∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ vaughanU N),
          |moebius d * Real.log ((n / d : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ vaughanU N),
          Real.log n := by
        apply Finset.sum_le_sum
        intro d hd
        rw [abs_mul]
        have hmu : |moebius d| ≤ 1 := by
          unfold moebius
          rw [← Int.cast_abs]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have hdvd : d ∣ n := (Finset.mem_filter.mp hd).2.1
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hnpos
        have hndvd : n / d ≤ n := Nat.div_le_self n d
        have hlog_le : |Real.log ((n / d : ℕ) : ℝ)| ≤ Real.log n := by
          rw [abs_of_nonneg]
          · apply Real.log_le_log
            · exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hnpos hdvd) hdpos)
            · exact_mod_cast hndvd
          · apply Real.log_nonneg
            have h1 : (1 : ℝ) ≤ ((n / d : ℕ) : ℝ) := by
              exact_mod_cast (Nat.one_le_div_iff hdpos).mpr (Nat.le_of_dvd hnpos hdvd)
            linarith
        calc |moebius d| * |Real.log ((n / d : ℕ) : ℝ)|
            ≤ 1 * Real.log n := mul_le_mul hmu hlog_le (abs_nonneg _) (by norm_num)
          _ = Real.log n := one_mul _
    _ = ((((Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ vaughanU N)).card : ℕ) : ℝ) * Real.log n := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n.divisors.card : ℝ) * Real.log n := by
        apply mul_le_mul_of_nonneg_right _ hlog_nonneg
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro d hd
        rw [Finset.mem_filter, Finset.mem_range] at hd
        rw [Nat.mem_divisors]
        exact ⟨hd.2.1, hnpos.ne'⟩

/-- `|Λ₁(m)| ≤ τ(m)·(1 + log(N+2))` for `m ≤ N` (log-uniform version). -/
lemma abs_vaughanLambda1_le_log (N m : ℕ) (hm : m ≤ N) :
    |vaughanLambda1 N m| ≤ (m.divisors.card : ℝ) * (1 + Real.log ((N : ℝ) + 2)) := by
  have h := abs_vaughanLambda1_le N m
  have hL : Real.log (m : ℝ) ≤ 1 + Real.log ((N : ℝ) + 2) := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · subst hm0
      simp only [Nat.cast_zero, Real.log_zero, zero_le]
      have hnn : (0:ℝ) ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
      linarith
    · have hpos : (0:ℝ) < m := by exact_mod_cast hmpos
      have hlog : Real.log (m : ℝ) ≤ Real.log ((N : ℝ) + 2) := by
        apply Real.log_le_log hpos
        push_cast
        have hcast : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
        linarith
      linarith
  calc |vaughanLambda1 N m| ≤ (m.divisors.card : ℝ) * Real.log (m : ℝ) := h
    _ ≤ (m.divisors.card : ℝ) * (1 + Real.log ((N : ℝ) + 2)) := by
        apply mul_le_mul_of_nonneg_left hL
        exact_mod_cast Nat.zero_le m.divisors.card

/-- Product expansion of `Λ₁` (pure algebra):
    `Λ₁(m)Λ₁(n) = Σ_{d|m,d≤U} Σ_{e|n,e≤U} μ(d)μ(e)·log(m/d)·log(n/e)`. -/
lemma vaughanLambda1_mul_expand (N m n : ℕ) :
    vaughanLambda1 N m * vaughanLambda1 N n
      = ∑ d ∈ (Finset.range (m+1)).filter (fun d => d ∣ m ∧ (d:ℝ) ≤ vaughanU N),
        ∑ e ∈ (Finset.range (n+1)).filter (fun e => e ∣ n ∧ (e:ℝ) ≤ vaughanU N),
          moebius d * moebius e * (Real.log ((m/d:ℕ):ℝ) * Real.log ((n/e:ℕ):ℝ)) := by
  unfold vaughanLambda1
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  ring

/-- `Λ₂(n) = −∑_{d | n, d ≤ U} μ(d) ∑_{e | n/d, e ≤ V} Λ(e)` (Definition 14.6, (14.6)). -/
def vaughanLambda2 (N : ℕ) (n : ℕ) : ℝ :=
  -∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ vaughanU N),
    moebius d *
      (∑ e ∈ (Finset.range ((n / d) + 1)).filter (fun e => e ∣ (n / d) ∧ (e : ℝ) ≤ vaughanV N),
        vonMangoldt e)

/-- `Λ₃(n) = ∑_{d | n, d > U} μ(d) ∑_{e | n/d, e > V} Λ(e)` (Definition 14.6, (14.7)). -/
def vaughanLambda3 (N : ℕ) (n : ℕ) : ℝ :=
  ∑ d ∈ (Finset.range (n + 1)).filter (fun d => d ∣ n ∧ vaughanU N < (d : ℝ)),
    moebius d *
      (∑ e ∈ (Finset.range ((n / d) + 1)).filter (fun e => e ∣ (n / d) ∧ vaughanV N < (e : ℝ)),
        vonMangoldt e)

/-! ## Exponential sums -/

/-- F1(alpha) = sum_{n≤N} Lambda1(n) e(n alpha). -/
def F1 (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), (vaughanLambda1 N n : ℂ) * e (α * (n : ℝ))

/-- `F1 N 0 = Σ_n Λ₁(n)` (value at `α = 0`). -/
lemma F1_zero (N : ℕ) : F1 N 0 = ((∑ n ∈ Finset.range (N + 1), vaughanLambda1 N n : ℝ) : ℂ) := by
  unfold F1
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp [e]

/-- F2(alpha) = sum_{n≤N} Lambda2(n) e(n alpha). -/
def F2 (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), (vaughanLambda2 N n : ℂ) * e (α * (n : ℝ))

/-- F3(alpha) = sum_{n≤N} Lambda3(n) e(n alpha). -/
def F3 (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), (vaughanLambda3 N n : ℂ) * e (α * (n : ℝ))

/-- `F2 N 0 = Σ_n Λ₂(n)` (value at `α = 0`). -/
lemma F2_zero (N : ℕ) : F2 N 0 = ((∑ n ∈ Finset.range (N + 1), vaughanLambda2 N n : ℝ) : ℂ) := by
  unfold F2
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp [e]

/-- `F3 N 0 = Σ_n Λ₃(n)` (value at `α = 0`). -/
lemma F3_zero (N : ℕ) : F3 N 0 = ((∑ n ∈ Finset.range (N + 1), vaughanLambda3 N n : ℝ) : ℂ) := by
  unfold F3
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp [e]

/-- `F_{≤V}(α) = ∑_{n≤V} Λ(n) e(nα)` (Corollary 14.8). -/
def F_leV (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => (n : ℝ) ≤ vaughanV N), (vonMangoldt n : ℂ) * e (α * (n : ℝ))

/-! ## Minor-arc integrals -/

/-- The minor-arc integral `∫_𝔪 f dα = ∫_{[0,1]∖𝔐} f`. -/
noncomputable def minorArcIntegral (𝔐 : Set ℝ) (f : ℝ → ℂ) : ℂ :=
  ∫ x in (Set.Icc (0 : ℝ) 1) \ 𝔐, f x

/-- Linearity of the minor-arc integral (sub). -/
theorem minorArcIntegral_sub (𝔐 : Set ℝ) (f g : ℝ → ℂ)
    (hf : MeasureTheory.IntegrableOn f (Set.Icc 0 1 \ 𝔐))
    (hg : MeasureTheory.IntegrableOn g (Set.Icc 0 1 \ 𝔐)) :
    minorArcIntegral 𝔐 (fun x => f x - g x) = minorArcIntegral 𝔐 f - minorArcIntegral 𝔐 g := by
  unfold minorArcIntegral
  rw [MeasureTheory.integral_sub hf hg]

/-- Linearity of the minor-arc integral (scalar). -/
theorem minorArcIntegral_smul (𝔐 : Set ℝ) (c : ℂ) (f : ℝ → ℂ) :
    minorArcIntegral 𝔐 (fun x => c * f x) = c * minorArcIntegral 𝔐 f := by
  unfold minorArcIntegral
  change ∫ (x : ℝ) in (Set.Icc 0 1 \ 𝔐), c • f x = c • ∫ (x : ℝ) in (Set.Icc 0 1 \ 𝔐), f x
  rw [MeasureTheory.integral_smul]

/-- The i-th Vaughan component of F (i = 1,2,3). -/
def vaughanF_component (i : ℕ) (N : ℕ) (α : ℝ) : ℂ :=
  if i = 1 then F1 N α else if i = 2 then F2 N α else F3 N α

/-- The j-th component of E_S (j = 1,2). -/
def vaughanE_component (j : ℕ) (N : ℕ) (α : ℝ) : ℂ :=
  if j = 1 then E1 N α else E2 N α

/-- V_𝔪 = ∫_𝔪 F·E_S·e(−Nα)(Definition 14.1;Vmin (majorArcs N) = V_𝔪). -/
def Vmin (𝔐 : Set ℝ) (N : ℕ) : ℂ :=
  minorArcIntegral 𝔐 (fun α => F N α * ES N α * e (-(N : ℝ) * α))

/-- C_𝔪 = ∫_𝔪 F²·e(−Nα)(Definition 14.1;Cmin (majorArcs N) = C_𝔪). -/
def Cmin (𝔐 : Set ℝ) (N : ℕ) : ℂ :=
  minorArcIntegral 𝔐 (fun α => F N α * F N α * e (-(N : ℝ) * α))

/-- I_𝔪 = ∫_𝔪 F·S₀·e(−Nα)(Lemma 14.2;Imin (majorArcs N) = I_𝔪). -/
def Imin (𝔐 : Set ℝ) (N : ℕ) : ℂ :=
  minorArcIntegral 𝔐 (fun α => F N α * S0 N α * e (-(N : ℝ) * α))

/-- V_m^{(i,j)} = ∫_m F_i E_j e(-N alpha) dalpha (Theorem 14.9). -/
def VminComp (𝔐 : Set ℝ) (N : ℕ) (i : ℕ) (j : ℕ) : ℂ :=
  minorArcIntegral 𝔐 (fun α => vaughanF_component i N α * vaughanE_component j N α * e (-(N : ℝ) * α))

/-- C_m^{(i,j)} = ∫_m F_i F_j e(-N alpha) dalpha (Remark 14.9a). -/
def CminComp (𝔐 : Set ℝ) (N : ℕ) (i : ℕ) (j : ℕ) : ℂ :=
  minorArcIntegral 𝔐 (fun α => vaughanF_component i N α * vaughanF_component j N α * e (-(N : ℝ) * α))

lemma continuous_e : Continuous e := by
  unfold e
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

lemma continuous_F (N : ℕ) : Continuous (fun α : ℝ => F N α) := by
  unfold F
  exact continuous_finsetSum (Finset.range (N+1)) (fun n hn => continuous_const.mul (continuous_e.comp (continuous_id.mul continuous_const)))

lemma continuous_S0 (N : ℕ) : Continuous (fun α : ℝ => S0 N α) := by
  unfold S0
  exact continuous_finsetSum ((Finset.range (N+1)).filter (fun p => p.Prime)) (fun p hp => continuous_e.comp (continuous_id.mul continuous_const))

/-- `F1` is continuous (finite exponential sum). -/
lemma continuous_F1 (N : ℕ) : Continuous (fun α : ℝ => F1 N α) := by
  unfold F1
  exact continuous_finsetSum (Finset.range (N+1)) (fun n hn => continuous_const.mul (continuous_e.comp (continuous_id.mul continuous_const)))

/-- `F2` is continuous (finite exponential sum). -/
lemma continuous_F2 (N : ℕ) : Continuous (fun α : ℝ => F2 N α) := by
  unfold F2
  exact continuous_finsetSum (Finset.range (N+1)) (fun n hn => continuous_const.mul (continuous_e.comp (continuous_id.mul continuous_const)))

/-- `F3` is continuous (finite exponential sum). -/
lemma continuous_F3 (N : ℕ) : Continuous (fun α : ℝ => F3 N α) := by
  unfold F3
  exact continuous_finsetSum (Finset.range (N+1)) (fun n hn => continuous_const.mul (continuous_e.comp (continuous_id.mul continuous_const)))

lemma integrableOn_F_mul_S0 (𝔐 : Set ℝ) (N : ℕ) :
    MeasureTheory.IntegrableOn (fun α => F N α * S0 N α * e (-(N:ℝ)*α)) (Set.Icc 0 1 \ 𝔐) := by
  have hcont : Continuous (fun α => F N α * S0 N α * e (-(N:ℝ)*α)) := by
    exact ((continuous_F N).mul (continuous_S0 N)).mul (continuous_e.comp (continuous_const.mul continuous_id))
  have hI : MeasureTheory.IntegrableOn (fun α => F N α * S0 N α * e (-(N:ℝ)*α)) (Set.Icc (0:ℝ) 1) := by
    exact ContinuousOn.integrableOn_Icc hcont.continuousOn
  exact hI.mono (by intro x hx; exact hx.1) (by measurability)

lemma integrableOn_F_mul_F (𝔐 : Set ℝ) (N : ℕ) :
    MeasureTheory.IntegrableOn (fun α => (1 / (logN N : ℂ)) * (F N α * F N α * e (-(N:ℝ)*α))) (Set.Icc 0 1 \ 𝔐) := by
  have hcont : Continuous (fun α => (1 / (logN N : ℂ)) * (F N α * F N α * e (-(N:ℝ)*α))) := by
    exact continuous_const.mul (((continuous_F N).mul (continuous_F N)).mul (continuous_e.comp (continuous_const.mul continuous_id)))
  have hI : MeasureTheory.IntegrableOn (fun α => (1 / (logN N : ℂ)) * (F N α * F N α * e (-(N:ℝ)*α))) (Set.Icc (0:ℝ) 1) := by
    exact ContinuousOn.integrableOn_Icc hcont.continuousOn
  exact hI.mono (by intro x hx; exact hx.1) (by measurability)

/-! ## Theorems -/

/-- Lemma 14.2 (two representations): `V_m = I_m − C_m/L`, where `I_m = ∫_m F S₀ e(−Nα)dα`.
    This is the minor-arc analogue of the Chapter 6 weight substitution `S₀ = F/L + E_S`. -/
theorem two_representations (𝔐 : Set ℝ) (N : ℕ) (hN : 1 < N) :
    Vmin 𝔐 N = Imin 𝔐 N - Cmin 𝔐 N / (logN N : ℂ) := by
  unfold Vmin Imin Cmin
  have hpoint : (fun α => F N α * ES N α * e (-(N : ℝ) * α)) =
      (fun α => F N α * S0 N α * e (-(N : ℝ) * α) - (1 / (logN N : ℂ)) * (F N α * F N α * e (-(N : ℝ) * α))) := by
    funext α
    have hES : ES N α = S0 N α - F N α / (logN N : ℂ) := by
      have h := weight_decomposition_identity N α hN
      rw [h]
      ring
    rw [hES]
    ring
  rw [hpoint]
  have hf : MeasureTheory.IntegrableOn (fun α => F N α * S0 N α * e (-(N : ℝ) * α)) (Set.Icc 0 1 \ 𝔐) := by
    exact integrableOn_F_mul_S0 𝔐 N
  have hg : MeasureTheory.IntegrableOn (fun α => (1 / (logN N : ℂ)) * (F N α * F N α * e (-(N : ℝ) * α))) (Set.Icc 0 1 \ 𝔐) := by
    exact integrableOn_F_mul_F 𝔐 N
  rw [minorArcIntegral_sub 𝔐 _ _ hf hg]
  rw [minorArcIntegral_smul 𝔐]
  ring

/-- Theorem 2.12 (Möbius inversion), for mathlib's von Mangoldt `Λ`:
    `Λ(n) = ∑_{d | n} μ(d) log(n/d)`. (Proved via `moebius_mul_log_eq_vonMangoldt`.) -/
theorem moebius_inversion_arithmetic (n : ℕ) :
    (ArithmeticFunction.vonMangoldt n : ℝ) = ∑ d ∈ n.divisors,
      moebius d * Real.log ((n / d : ℕ) : ℝ) := by
  rw [← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]
  rw [ArithmeticFunction.mul_apply]
  change (∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * ArithmeticFunction.log x.2) =
    ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)
  rw [Nat.sum_divisorsAntidiagonal (fun i j => ((ArithmeticFunction.moebius i : ℤ) : ℝ) * ArithmeticFunction.log j)]
  simp [ArithmeticFunction.log_apply]

/-- `log m = ∑_{e | m} Λ(e)` (the identity `log = Λ * 1`), connected to our `vonMangoldt`. -/
lemma log_eq_sum_vonMangoldt (m : ℕ) :
    Real.log (m : ℝ) = ∑ e ∈ m.divisors, vonMangoldt e := by
  rw [← ArithmeticFunction.vonMangoldt_sum]
  congr 1
  ext e
  exact (vonMangoldt_eq_arithmetic e).symm

/-- Step 2 of the Vaughan proof: `Σ μ(d) log(n/d) = Σ μ(d) Σ_{e | n/d} Λ(e)`. -/
lemma moebius_log_eq (n : ℕ) :
    (∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)) =
    (∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (∑ e ∈ (n / d).divisors, vonMangoldt e)) := by
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [log_eq_sum_vonMangoldt (n / d)]

/-- The Möbius sum identity: `∑_{d | n} μ(d) = 1_{n=1}` (in particular `0` for `n > 1`).
    This is the key cancellation in the Vaughan identity (Theorem 14.7). -/
lemma moebius_sum (n : ℕ) :
    (∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
  rw [ArithmeticFunction.coe_zeta_mul_apply] at h
  change (∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) = (if n = 1 then 1 else 0) at h
  exact h

/-! ## Known challenge: the divisor double-sum swap

The Vaughan identity (Theorem 14.7) needs the double-sum swap
`∑_{d|n} ∑_{e|n/d} f d e = ∑_{e|n} ∑_{d|n/e} f d e`. Status:

- `sum_nbij` + `heq_of_eq` proves the injectivity, and the divisibility
  conditions via `Nat.dvd_div_iff_mul_dvd` + `Nat.not_lt_of_ge`;
- BLOCKED on the surjectivity: `Sigma.eta q` fails because the sigma
  constructor `⟨p.snd, p.fst⟩` does not beta-reduce definitionally
  (`(fun p => ⟨p.snd, p.fst⟩) ⟨q.snd, q.fst⟩` is not `⟨q.fst, q.snd⟩`).

Alternative routes (to be tried):
1. `divisorsAntidiagonal` symmetry (`Divisors.lean:348`) + the triple
   factorization `de|n ⟺ ∃m, de = n/m`;
2. indicator + `Finset.sum_comm` on a fixed `Finset.range (n+1)`.
-/

/-- Lemma 14.3 (Möbius inversion): `Λ(n) = ∑_{d | n} μ(d) log(n/d)` (Theorem 2.12). -/
theorem moebius_inversion (n : ℕ) :
    vonMangoldt n = ∑ d ∈ (Finset.range (n + 1)).filter (fun d => d ∣ n),
      moebius d * Real.log ((n / d : ℕ) : ℝ) := by
  rw [vonMangoldt_eq_arithmetic, moebius_inversion_arithmetic n]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [← Nat.filter_dvd_eq_divisors hn]

/-- Corollary 14.4: with `Φ_d(α) = ∑_{m≤N/d} log m · e(dmα)`, one has
    `F(α) = ∑_{d≤N} μ(d) Φ_d(α)`. -/
lemma sum_divisors_swap {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → ℕ → M) :
    (∑ n ∈ Finset.range (N + 1), ∑ d ∈ n.divisors, f d (n / d)) =
    (∑ d ∈ (Finset.range (N + 1)).filter (fun d => 0 < d),
       ∑ m ∈ (Finset.range (N / d + 1)).filter (fun m => 0 < m), f d m) := by
  classical
  rw [Finset.sum_sigma' (Finset.range (N + 1)) (fun n => n.divisors) (fun n d => f d (n / d))]
  rw [Finset.sum_sigma' ((Finset.range (N + 1)).filter (fun d => 0 < d)) (fun d => (Finset.range (N / d + 1)).filter (fun m => 0 < m)) (fun d m => f d m)]
  refine Finset.sum_bij (fun x hx => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rcases x with ⟨n, d⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hn, hd⟩
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn_pos
    constructor
    · constructor
      · exact Nat.lt_of_le_of_lt (Nat.divisor_le hd) hn
      · exact hd_pos
    · constructor
      · exact Nat.lt_of_le_of_lt (Nat.div_le_div_right (Nat.le_of_lt_succ (by omega))) (Nat.lt_succ_self (N / d))
      · exact Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) hd_pos
  · intro x hx y hy hxy
    rcases x with ⟨n, d⟩; rcases y with ⟨n', d'⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hx hy
    rcases (Sigma.mk.inj_iff.mp hxy) with ⟨hd, hnd⟩
    subst hd
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hx.2
    have hdvd' : d ∣ n' := Nat.dvd_of_mem_divisors hy.2
    refine Sigma.ext ?_ ?_
    · have hnd' : n / d = n' / d := eq_of_heq hnd
      calc n = (n / d) * d := (Nat.div_mul_cancel hdvd).symm
        _ = (n' / d) * d := by rw [hnd']
        _ = n' := Nat.div_mul_cancel hdvd'
    · exact HEq.rfl
  · intro b hb
    rcases b with ⟨d, m⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hb
    rcases hb with ⟨⟨hd, hdpos⟩, ⟨hm, hmpos⟩⟩
    refine ⟨⟨d * m, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      constructor
      · have hmd : m * d ≤ N := Nat.mul_le_of_le_div d m N (Nat.le_of_lt_succ (by omega))
        exact Nat.lt_of_le_of_lt (by simpa [mul_comm] using hmd) (Nat.lt_succ_self N)
      · rw [Nat.mem_divisors]
        constructor
        · exact ⟨m, by rw [mul_comm]⟩
        · exact Nat.ne_of_gt (Nat.mul_pos hdpos hmpos)
    · simp only [Sigma.mk.inj_iff]
      constructor
      · trivial
      · exact heq_of_eq (Nat.mul_div_right m hdpos)
  · intro x hx
    rfl

theorem F_moebius_decomposition (N : ℕ) (α : ℝ) :
    F N α = ∑ d ∈ (Finset.range (N + 1)).filter (fun d => 0 < d), (moebius d : ℂ) *
      (∑ m ∈ Finset.range (N / d + 1), (Real.log (m : ℝ) : ℂ) * e (α * (d : ℝ) * (m : ℝ))) := by
  unfold F
  rw [Finset.sum_congr rfl (fun n hn => by rw [moebius_inversion n])]
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul]
  simp_rw [Finset.sum_mul]
  have hsum : (∑ n ∈ Finset.range (N + 1), ∑ d ∈ (Finset.range (n + 1)).filter (fun d => d ∣ n),
        (moebius d : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) * e (α * (n : ℝ))) =
      (∑ n ∈ Finset.range (N + 1), ∑ d ∈ n.divisors,
        (moebius d : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) * e (α * (d : ℝ) * ((n / d : ℕ) : ℝ))) := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · rw [Nat.filter_dvd_eq_divisors hn0]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      rw [show (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) from by
        exact_mod_cast ((Nat.div_mul_cancel hdvd).symm.trans (Nat.mul_comm (n / d) d))]
      ring_nf
  rw [hsum]
  rw [sum_divisors_swap N (fun d m => (moebius d : ℂ) * (Real.log (m : ℝ) : ℂ) * e (α * (d : ℝ) * (m : ℝ)))]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  by_cases hm0 : 0 < m
  · simp [hm0]
  · have hmz : m = 0 := by omega
    subst hmz
    simp [Real.log_zero]


/-- §14.3: Möbius expansion of `F1`: `F1(α) = Σ_{d≤U} μ(d)·Φ_d(α)`,
    `Φ_d(α) = Σ_{m≤N/d} log m · e(mdα)` (finite Dirichlet polynomial). -/
lemma F1_moebius_expansion (N : ℕ) (α : ℝ) :
    F1 N α = ∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N),
      (moebius d : ℂ) * (∑ m ∈ Finset.range (N / d + 1), (Real.log (m : ℝ) : ℂ) * e (α * (d : ℝ) * (m : ℝ))) := by
  unfold F1
  simp_rw [vaughanLambda1]
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul]
  simp_rw [Finset.sum_mul]
  have hsum : (∑ n ∈ Finset.range (N + 1),
        ∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ vaughanU N),
        (moebius d : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) * e (α * (n : ℝ))) =
      (∑ n ∈ Finset.range (N + 1), ∑ d ∈ n.divisors,
        (if (d : ℝ) ≤ vaughanU N then
          (moebius d : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) * e (α * (d : ℝ) * ((n / d : ℕ) : ℝ))
        else 0)) := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · rw [← Finset.filter_filter, Nat.filter_dvd_eq_divisors hn0, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [Nat.mem_divisors] at hd
      obtain ⟨hdvd, _⟩ := hd
      by_cases hdU : (d : ℝ) ≤ vaughanU N
      · simp only [if_pos hdU]
        rw [show (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) from by
          exact_mod_cast ((Nat.div_mul_cancel hdvd).symm.trans (Nat.mul_comm (n / d) d))]
        ring_nf
      · simp only [if_neg hdU]
  rw [hsum]
  rw [sum_divisors_swap N (fun d m => if (d : ℝ) ≤ vaughanU N then
    (moebius d : ℂ) * (Real.log (m : ℝ) : ℂ) * e (α * (d : ℝ) * (m : ℝ)) else 0)]
  symm
  rw [show (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N)
        = ((Finset.range (N + 1)).filter (fun d : ℕ => 0 < d)).filter
            (fun d : ℕ => (d : ℝ) ≤ vaughanU N) from by
      rw [Finset.filter_filter]]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  by_cases hdU : (d : ℝ) ≤ vaughanU N
  · simp only [if_pos hdU]
    have hinner : (∑ m ∈ (Finset.range (N / d + 1)).filter (fun m => 0 < m),
              (moebius d : ℂ) * (Real.log (m : ℝ) : ℂ) * e (α * (d : ℝ) * (m : ℝ)))
          = ∑ m ∈ Finset.range (N / d + 1),
              (moebius d : ℂ) * (Real.log (m : ℝ) : ℂ) * e (α * (d : ℝ) * (m : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      by_cases hm0 : 0 < m
      · simp only [if_pos hm0]
      · have hmz : m = 0 := by omega
        subst hmz
        simp [Real.log_zero]
    rw [hinner, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  · simp only [if_neg hdU]
    simp
/-! ## Original Theorem 14.7 (Vaughan identity): `Λ = Λ₁ + Λ₂ + Λ₃` for `n > V`

Grouping into four blocks (original L1761-1776):
`Λ = μ * log = μ * (Λ * ζ)`; split `μ = μ_{≤U} + μ_{>U}` and `Λ = Λ_{≤V} + Λ_{>V}`:
(A)+(B) `μ_{≤U}*log = Λ₁`, (C) `μ_{>U}*Λ_{≤V}*ζ = Λ_{≤V} + Λ₂`, (D) `μ_{>U}*Λ_{>V}*ζ = Λ₃`. -/

/-- The `d ≤ U` truncation of μ (Type I part, Definition 14.6). -/
def muLeU (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n : ℝ) ≤ vaughanU N then moebius n else 0, by
    split_ifs with h
    · simp [moebius]
    · rfl⟩

/-- The `d > U` part of μ (Type II part). -/
def muGtU (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if vaughanU N < (n : ℝ) then moebius n else 0, by
    split_ifs with h
    · simp [moebius]
    · rfl⟩

/-- The `e ≤ V` truncation of `Λ` (Type I (short) part). -/
def vaughanLambdaLeV (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n : ℝ) ≤ vaughanV N then vonMangoldt n else 0, by
    split_ifs with h
    · simp [vonMangoldt]
    · rfl⟩

/-- The `e > V` part of `Λ` (Type II part). -/
def vaughanLambdaGtV (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if vaughanV N < (n : ℝ) then vonMangoldt n else 0, by
    split_ifs with h
    · simp [vonMangoldt]
    · rfl⟩

/-- `muLeU + muGtU = μ` (truncation identity). -/
lemma muLeU_add_muGtU (N : ℕ) :
    muLeU N + muGtU N = (ArithmeticFunction.moebius : ArithmeticFunction ℝ) := by
  ext n
  change (if (n : ℝ) ≤ vaughanU N then moebius n else 0)
      + (if vaughanU N < (n : ℝ) then moebius n else 0) = moebius n
  by_cases h : (n : ℝ) ≤ vaughanU N
  · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
  · rw [if_neg h, if_pos (lt_of_not_ge h), zero_add]


/-- `Λ` as an `ArithmeticFunction ℝ` (project's `vonMangoldt`). -/
def LambdaArith : ArithmeticFunction ℝ :=
  ⟨vonMangoldt, by simp [vonMangoldt]⟩

@[simp] lemma LambdaArith_apply (n : ℕ) : LambdaArith n = vonMangoldt n := rfl

/-- `Λ_{≤V} + Λ_{>V} = Λ` (truncation identity). -/
lemma vaughanLambdaLeV_add_GtV (N : ℕ) :
    vaughanLambdaLeV N + vaughanLambdaGtV N = LambdaArith := by
  ext n
  change (if (n : ℝ) ≤ vaughanV N then vonMangoldt n else 0)
      + (if vaughanV N < (n : ℝ) then vonMangoldt n else 0) = vonMangoldt n
  by_cases h : (n : ℝ) ≤ vaughanV N
  · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
  · rw [if_neg h, if_pos (lt_of_not_ge h), zero_add]

/-- `Λ = μ * log` (`ArithmeticFunction` form; original (14.8a)). -/
lemma LambdaArith_eq_moebius_mul_log :
    LambdaArith = (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log := by
  rw [ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]
  ext n
  rw [LambdaArith_apply]
  exact vonMangoldt_eq_arithmetic n

/-- `Λ * ζ = log` (`ArithmeticFunction` form; original `log m = Σ_{e|m}Λ(e)`). -/
lemma LambdaArith_mul_zeta :
    LambdaArith * ArithmeticFunction.zeta = ArithmeticFunction.log := by
  ext n
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  simp only [LambdaArith_apply]
  change (∑ i ∈ n.divisors, vonMangoldt i) = Real.log (n : ℝ)
  exact (log_eq_sum_vonMangoldt n).symm

/-- Block (A)+(B): `(μ_{≤U} * log)(n) = Λ₁(n)` (original L1768). -/
lemma muLeU_mul_log_apply (N n : ℕ) (hn : n ≠ 0) :
    ((muLeU N * ArithmeticFunction.log) n) = vaughanLambda1 N n := by
  rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d m => (muLeU N) d * ArithmeticFunction.log m)]
  rw [show vaughanLambda1 N n
        = ∑ d ∈ n.divisors, (if (d:ℝ) ≤ vaughanU N then moebius d * Real.log ((n/d:ℕ):ℝ) else 0) from by
    unfold vaughanLambda1
    rw [show (Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ vaughanU N)
          = ((Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n)).filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N) from by
      rw [← Finset.filter_filter]]
    rw [Nat.filter_dvd_eq_divisors hn, Finset.sum_filter]]
  apply Finset.sum_congr rfl
  intro d hd
  change (if (d:ℝ) ≤ vaughanU N then moebius d else 0) * Real.log ((n/d:ℕ):ℝ)
      = if (d:ℝ) ≤ vaughanU N then moebius d * Real.log ((n/d:ℕ):ℝ) else 0
  by_cases h : (d:ℝ) ≤ vaughanU N
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, zero_mul]

/-- Block (D): `(μ_{>U} * Λ_{>V} * ζ)(n) = Λ₃(n)` (original L1773). -/
lemma muGtU_mul_LambdaGtV_mul_zeta_apply (N n : ℕ) (hn : n ≠ 0) :
    ((muGtU N * vaughanLambdaGtV N * ArithmeticFunction.zeta) n) = vaughanLambda3 N n := by
  unfold vaughanLambda3
  rw [mul_assoc, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d m => (muGtU N) d * (vaughanLambdaGtV N * ArithmeticFunction.zeta) m)]
  rw [show (Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n ∧ vaughanU N < (d : ℝ))
        = n.divisors.filter (fun d : ℕ => vaughanU N < (d : ℝ)) from by
    rw [← Finset.filter_filter, Nat.filter_dvd_eq_divisors hn]]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hdU : vaughanU N < (d : ℝ)
  · rw [if_pos hdU]
    have hmu : (muGtU N) d = moebius d := by
      change (if vaughanU N < (d:ℝ) then moebius d else 0) = moebius d
      rw [if_pos hdU]
    rw [hmu]
    congr 1
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    have hnd : n / d ≠ 0 := by
      obtain ⟨hdvd, hn0'⟩ := Nat.mem_divisors.mp hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0')
      exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0') hdvd) hdpos).ne'
    rw [show (Finset.range (n / d + 1)).filter (fun e : ℕ => e ∣ n / d ∧ vaughanV N < (e : ℝ))
          = (n / d).divisors.filter (fun e : ℕ => vaughanV N < (e : ℝ)) from by
      rw [← Finset.filter_filter, Nat.filter_dvd_eq_divisors hnd]]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    by_cases heV : vaughanV N < (e : ℝ)
    · rw [if_pos heV]
      change (vaughanLambdaGtV N) e = vonMangoldt e
      change (if vaughanV N < (e:ℝ) then vonMangoldt e else 0) = vonMangoldt e
      rw [if_pos heV]
    · rw [if_neg heV]
      change (vaughanLambdaGtV N) e = 0
      change (if vaughanV N < (e:ℝ) then vonMangoldt e else 0) = 0
      rw [if_neg heV]
  · rw [if_neg hdU]
    have hmu : (muGtU N) d = 0 := by
      change (if vaughanU N < (d:ℝ) then moebius d else 0) = 0
      rw [if_neg hdU]
    rw [hmu, zero_mul]

/-- Block (C): `(μ_{>U} * Λ_{≤V} * ζ)(n) = Λ₂(n)` for `n > V` (original L1769-1771). -/
lemma muGtU_mul_LambdaLeV_mul_zeta_apply (N n : ℕ) (hn : vaughanV N < (n : ℝ)) :
    ((muGtU N * vaughanLambdaLeV N * ArithmeticFunction.zeta) n) = vaughanLambda2 N n := by
  have hn0 : n ≠ 0 := by
    intro h
    rw [h] at hn
    simp only [Nat.cast_zero] at hn
    have := vaughanV_nonneg N
    linarith
  have hsum : muGtU N * vaughanLambdaLeV N * ArithmeticFunction.zeta
      + muLeU N * vaughanLambdaLeV N * ArithmeticFunction.zeta
      = (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * vaughanLambdaLeV N * ArithmeticFunction.zeta := by
    rw [← add_mul, ← add_mul, add_comm (muGtU N) (muLeU N), muLeU_add_muGtU]
  have heq : (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * vaughanLambdaLeV N * ArithmeticFunction.zeta
      = vaughanLambdaLeV N := by
    calc (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * vaughanLambdaLeV N * ArithmeticFunction.zeta
        = ArithmeticFunction.moebius * (vaughanLambdaLeV N * ArithmeticFunction.zeta) := by rw [mul_assoc]
      _ = ArithmeticFunction.moebius * (ArithmeticFunction.zeta * vaughanLambdaLeV N) := by
            rw [mul_comm (vaughanLambdaLeV N) ArithmeticFunction.zeta]
      _ = (ArithmeticFunction.moebius * ArithmeticFunction.zeta) * vaughanLambdaLeV N := by rw [← mul_assoc]
      _ = 1 * vaughanLambdaLeV N := by rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]
      _ = vaughanLambdaLeV N := by rw [one_mul]
  have hLV0 : vaughanLambdaLeV N n = 0 := by
    change (if (n:ℝ) ≤ vaughanV N then vonMangoldt n else 0) = 0
    rw [if_neg (not_le.mpr hn)]
  have hA : ((muGtU N * vaughanLambdaLeV N * ArithmeticFunction.zeta) n)
      = -((muLeU N * vaughanLambdaLeV N * ArithmeticFunction.zeta) n) := by
    have hval := congrArg (fun f : ArithmeticFunction ℝ => f n) hsum
    change ((muGtU N * vaughanLambdaLeV N * ArithmeticFunction.zeta) n)
        + ((muLeU N * vaughanLambdaLeV N * ArithmeticFunction.zeta) n)
        = ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * vaughanLambdaLeV N * ArithmeticFunction.zeta) n at hval
    rw [heq, hLV0] at hval
    linarith
  have hL2 : vaughanLambda2 N n = -((muLeU N * vaughanLambdaLeV N * ArithmeticFunction.zeta) n) := by
    unfold vaughanLambda2
    rw [neg_inj]
    rw [mul_assoc, ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun d m => (muLeU N) d * (vaughanLambdaLeV N * ArithmeticFunction.zeta) m)]
    rw [show (Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ vaughanU N)
          = n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N) from by
      rw [← Finset.filter_filter, Nat.filter_dvd_eq_divisors hn0]]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hdU : (d : ℝ) ≤ vaughanU N
    · rw [if_pos hdU]
      have hmu : (muLeU N) d = moebius d := by
        change (if (d:ℝ) ≤ vaughanU N then moebius d else 0) = moebius d
        rw [if_pos hdU]
      rw [hmu]
      congr 1
      rw [ArithmeticFunction.coe_mul_zeta_apply]
      obtain ⟨hdvd, hn0'⟩ := Nat.mem_divisors.mp hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0')
      have hnd : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0') hdvd) hdpos).ne'
      rw [show (Finset.range (n / d + 1)).filter (fun e : ℕ => e ∣ n / d ∧ (e : ℝ) ≤ vaughanV N)
            = (n / d).divisors.filter (fun e : ℕ => (e : ℝ) ≤ vaughanV N) from by
        rw [← Finset.filter_filter, Nat.filter_dvd_eq_divisors hnd]]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      by_cases heV : (e : ℝ) ≤ vaughanV N
      · rw [if_pos heV]
        change vonMangoldt e = (vaughanLambdaLeV N) e
        change vonMangoldt e = (if (e:ℝ) ≤ vaughanV N then vonMangoldt e else 0)
        rw [if_pos heV]
      · rw [if_neg heV]
        change 0 = (vaughanLambdaLeV N) e
        change 0 = (if (e:ℝ) ≤ vaughanV N then vonMangoldt e else 0)
        rw [if_neg heV]
    · rw [if_neg hdU]
      have hmu : (muLeU N) d = 0 := by
        change (if (d:ℝ) ≤ vaughanU N then moebius d else 0) = 0
        rw [if_neg hdU]
      rw [hmu, zero_mul]
  rw [hA, hL2]
/-- Original Theorem 14.7 (Vaughan identity): for `n > V`, `Λ(n) = Λ₁(n) + Λ₂(n) + Λ₃(n)`. -/
theorem vaughan_identity (N n : ℕ) (hn : vaughanV N < (n : ℝ)) :
    vonMangoldt n = vaughanLambda1 N n + vaughanLambda2 N n + vaughanLambda3 N n := by
  have hn0 : n ≠ 0 := by
    intro h
    rw [h] at hn
    simp only [Nat.cast_zero] at hn
    have := vaughanV_nonneg N
    linarith
  have hval : vonMangoldt n = ((muLeU N * ArithmeticFunction.log) n)
      + ((muGtU N * vaughanLambdaLeV N * ArithmeticFunction.zeta) n)
      + ((muGtU N * vaughanLambdaGtV N * ArithmeticFunction.zeta) n) := by
    have h1 : vonMangoldt n = ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log) n := by
      rw [← LambdaArith_eq_moebius_mul_log, LambdaArith_apply]
    have h2 : ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log) n
        = ((muLeU N * ArithmeticFunction.log) n) + ((muGtU N * ArithmeticFunction.log) n) := by
      rw [← muLeU_add_muGtU N, add_mul]
      rfl
    have h3 : (muGtU N * ArithmeticFunction.log)
        = muGtU N * vaughanLambdaLeV N * ArithmeticFunction.zeta
          + muGtU N * vaughanLambdaGtV N * ArithmeticFunction.zeta := by
      rw [← LambdaArith_mul_zeta, ← vaughanLambdaLeV_add_GtV]
      ring
    have h3' : ((muGtU N * ArithmeticFunction.log) n)
        = ((muGtU N * vaughanLambdaLeV N * ArithmeticFunction.zeta) n)
          + ((muGtU N * vaughanLambdaGtV N * ArithmeticFunction.zeta) n) := by
      rw [h3]
      rfl
    rw [h1, h2, h3']
    ring
  rw [hval, muLeU_mul_log_apply N n hn0,
      muGtU_mul_LambdaLeV_mul_zeta_apply N n hn,
      muGtU_mul_LambdaGtV_mul_zeta_apply N n hn0]
/-! ## Λ₁ = Λ on n ≤ U -/

/-- When `n ≤ U`, `Λ₁(n) = Λ(n)` (key property of the Vaughan truncation) -/
lemma vaughanLambda1_eq_vonMangoldt_of_le (N n : ℕ) (hn : (n:ℝ) ≤ vaughanU N) :
    vaughanLambda1 N n = vonMangoldt n := by
  rcases Nat.eq_zero_or_pos n with h0 | hn0
  · subst h0
    unfold vaughanLambda1
    simp [vonMangoldt_zero]
  have h1 : vonMangoldt n = ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log) n := by
    rw [← LambdaArith_eq_moebius_mul_log, LambdaArith_apply]
  have h2 : ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log) n
      = ((muLeU N * ArithmeticFunction.log) n) + ((muGtU N * ArithmeticFunction.log) n) := by
    rw [← muLeU_add_muGtU N, add_mul]
    rfl
  have h3 : ((muGtU N * ArithmeticFunction.log) n) = 0 := by
    rw [ArithmeticFunction.mul_apply]
    apply Finset.sum_eq_zero
    rintro ⟨d, m⟩ hd
    rw [Nat.mem_divisorsAntidiagonal] at hd
    obtain ⟨hmul, hn0'⟩ := hd
    have hdU : ¬ (vaughanU N < (d:ℝ)) := by
      have hdvd : d ∣ n := ⟨m, hmul.symm⟩
      have hdn : d ≤ n := Nat.le_of_dvd hn0 hdvd
      have hdn' : (d:ℝ) ≤ (n:ℝ) := by exact_mod_cast hdn
      linarith
    have hmu : muGtU N d = 0 := by
      unfold muGtU
      simp [hdU]
    rw [hmu, zero_mul]
  rw [h1, h2, h3, add_zero]
  exact (muLeU_mul_log_apply N n (Nat.pos_iff_ne_zero.mp hn0)).symm

/-- Original Corollary 14.8 (tail part): on `V < n ≤ N`, `Λ = Λ₁ + Λ₂ + Λ₃`. -/
theorem F_tail_eq_sum_components (N : ℕ) (α : ℝ) :
    (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => vaughanV N < (n:ℝ)),
        (vonMangoldt n : ℂ) * e (α * (n:ℝ)))
      = (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => vaughanV N < (n:ℝ)),
          (vaughanLambda1 N n : ℂ) * e (α * (n:ℝ)))
        + (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => vaughanV N < (n:ℝ)),
          (vaughanLambda2 N n : ℂ) * e (α * (n:ℝ)))
        + (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => vaughanV N < (n:ℝ)),
          (vaughanLambda3 N n : ℂ) * e (α * (n:ℝ))) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.mem_filter] at hn
  have hv : vaughanV N < (n : ℝ) := hn.2
  rw [vaughan_identity N n hv]
  push_cast
  ring

/-- Original Corollary 14.8 (full): `F = F₁ + F₂ + F₃ + [V-part correction]`,
    where the V-part collects the `n ≤ V` terms. -/
theorem F_eq_components_add_small (N : ℕ) (α : ℝ) :
    F N α
      = (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => vaughanV N < (n:ℝ)),
          (vaughanLambda1 N n : ℂ) * e (α * (n:ℝ)))
        + (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => vaughanV N < (n:ℝ)),
          (vaughanLambda2 N n : ℂ) * e (α * (n:ℝ)))
        + (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => vaughanV N < (n:ℝ)),
          (vaughanLambda3 N n : ℂ) * e (α * (n:ℝ)))
        + (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬(vaughanV N < (n:ℝ))),
          (vonMangoldt n : ℂ) * e (α * (n:ℝ))) := by
  unfold F
  -- split F into the tail V < n and the small part n ≤ V
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N+1)) (fun n => vaughanV N < (n:ℝ))]
  rw [F_tail_eq_sum_components]

/-! ## F - F1 = (Lambda_2 + Lambda_3) tail -/

/-- **Key relation**: `F − F₁ = Σ_{n>V}(Λ₂+Λ₃)e` (using `Λ₁ = Λ` on `n ≤ V = U`) -/
lemma F_sub_F1_eq (N : ℕ) (α : ℝ) :
    F N α - F1 N α
      = (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => vaughanV N < (n:ℝ)),
          (vaughanLambda2 N n : ℂ) * e (α * (n:ℝ)))
        + (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => vaughanV N < (n:ℝ)),
          (vaughanLambda3 N n : ℂ) * e (α * (n:ℝ))) := by
  rw [F_eq_components_add_small]
  -- split F1
  have hF1split : F1 N α
      = (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => vaughanV N < (n:ℝ)),
          (vaughanLambda1 N n : ℂ) * e (α * (n:ℝ)))
        + (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
          (vaughanLambda1 N n : ℂ) * e (α * (n:ℝ))) := by
    unfold F1
    rw [Finset.sum_filter_add_sum_filter_not]
  -- on the small part Λ₁ = Λ
  have hsmall : (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
        (vaughanLambda1 N n : ℂ) * e (α * (n:ℝ)))
      = (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
        (vonMangoldt n : ℂ) * e (α * (n:ℝ))) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, hnsmall⟩ := hn
    have hVU : vaughanV N = vaughanU N := rfl
    have hnU : (n:ℝ) ≤ vaughanU N := by
      rw [← hVU]
      exact not_lt.mp hnsmall
    rw [vaughanLambda1_eq_vonMangoldt_of_le N n hnU]
  rw [hF1split, hsmall]
  ring

/-! ## Lambda_3 vanishes on n <= V -/

/-- When `n ≤ V`, `Λ₃(n) = 0` (`e > V` contradicts `e | n/d`) -/
lemma vaughanLambda3_eq_zero_of_le (N n : ℕ) (hn : (n:ℝ) ≤ vaughanV N) :
    vaughanLambda3 N n = 0 := by
  unfold vaughanLambda3
  apply Finset.sum_eq_zero
  intro d hd
  rw [Finset.mem_filter] at hd
  obtain ⟨hdN, hdvd, hdU⟩ := hd
  have hinner : (∑ e ∈ (Finset.range ((n / d) + 1)).filter (fun e => e ∣ (n / d) ∧ vaughanV N < (e : ℝ)), vonMangoldt e) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    rw [Finset.mem_filter, Finset.mem_range] at he
    obtain ⟨he_range, hedvd, heV⟩ := he
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      have he_range1 : e < 1 := by simpa using he_range
      have he0 : e = 0 := Nat.lt_one_iff.mp he_range1
      subst he0
      simp at heV
      linarith [vaughanV_nonneg N]
    · have hndpos : 0 < n / d := by
        rcases Nat.eq_zero_or_pos d with hd0 | hdpos
        · subst hd0
          simp at hdvd
          subst hdvd
          omega
        · exact Nat.div_pos (Nat.le_of_dvd hnpos hdvd) hdpos
      have he_le_nd : e ≤ n / d := Nat.le_of_dvd hndpos hedvd
      have he_le_n : e ≤ n := le_trans he_le_nd (Nat.div_le_self n d)
      have he_le_V : (e:ℝ) ≤ vaughanV N := by
        calc (e:ℝ) ≤ (n:ℝ) := by exact_mod_cast he_le_n
          _ ≤ vaughanV N := hn
      linarith
  rw [hinner, mul_zero]

/-- `F = F₁ + Λ₂ tail + Λ₃ tail` (convenient form) -/
lemma F_eq_F1_add_tails (N : ℕ) (α : ℝ) :
    F N α = F1 N α
      + (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => vaughanV N < (n:ℝ)),
          (vaughanLambda2 N n : ℂ) * e (α * (n:ℝ)))
      + (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => vaughanV N < (n:ℝ)),
          (vaughanLambda3 N n : ℂ) * e (α * (n:ℝ))) := by
  have h := F_sub_F1_eq N α
  linear_combination h


/-! ## 22 items moved in from Ch17 (Ch15 dependency closure, MOVE) -/

/-- kappa(k) = ∫_m e(k alpha) dalpha (Definition 15.2 / Theorem 17.1), the minor-arc Fourier coefficient. -/
def kappa (N : ℕ) (k : ℤ) : ℝ :=
  ∫ α in minorArcs N, (e ((k : ℝ) * α)).re

/-- `1 - 1/x ≤ log x` for `x ≥ 1`. -/
lemma one_sub_inv_le_log {x : ℝ} (hx : 1 ≤ x) : 1 - x⁻¹ ≤ Real.log x := by
  have hxpos : 0 < x := by linarith
  have hlog : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
  rw [Real.log_inv] at hlog
  linarith

/-- `1/k ≤ log k − log(k−1)` for `k ≥ 2`. -/
lemma inv_le_log_sub (k : ℕ) (hk : 2 ≤ k) :
    (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1pos : 0 < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hx : (1 : ℝ) ≤ (k : ℝ) / ((k - 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hk1pos]
    nlinarith [show ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) from by exact_mod_cast (by omega : (k - 1 : ℕ) ≤ k)]
  have h := one_sub_inv_le_log hx
  rw [show ((k : ℝ) / ((k - 1 : ℕ) : ℝ))⁻¹ = ((k - 1 : ℕ) : ℝ) / (k : ℝ) from by rw [inv_div]] at h
  have hleft : (1 : ℝ) - ((k - 1 : ℕ) : ℝ) / (k : ℝ) = (1 : ℝ) / (k : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp [hkne]
    ring
  rw [hleft] at h
  rw [Real.log_div hkpos.ne' hk1pos.ne'] at h
  exact h

/-- Harmonic bound: `∑_{k=0}^n 1/(k+1) ≤ 1 + log(n+1)`. -/
lemma harmonic_le (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep := inv_le_log_sub (n + 2) (by omega)
      have hstep' : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) := by
        simpa [show n + 2 - 1 = n + 1 from by omega] using hstep
      calc
        (∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) + (1 : ℝ) / ((n + 2 : ℕ) : ℝ)
            ≤ (1 + Real.log ((n + 1 : ℕ) : ℝ)) + (1 : ℝ) / ((n + 2 : ℕ) : ℝ) := by linarith [ih]
        _ ≤ (1 + Real.log ((n + 1 : ℕ) : ℝ)) + (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) := by linarith [hstep']
        _ = 1 + Real.log ((n + 2 : ℕ) : ℝ) := by ring

/-- `∑_{d=1}^N f d = ∑_{e ∈ range N} f(e+1)`. -/
lemma sum_filter_pos_eq {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    (∑ d ∈ (Finset.range (N + 1)).filter (fun d => 0 < d), f d) =
      ∑ e ∈ Finset.range N, f (e + 1) := by
  refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
    omega
  · intro d₁ hd₁ d₂ hd₂ h
    simp only [Finset.mem_filter, Finset.mem_range] at hd₁ hd₂
    omega
  · intro e he
    simp only [Finset.mem_range] at he
    refine ⟨e + 1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · omega
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]

/-- `gcd(a,b) = ∑_{g | gcd(a,b)} φ(g)` (totient identity). -/
lemma gcd_eq_sum_totient (a b : ℕ) :
    (Nat.gcd a b : ℝ) = ∑ g ∈ (Nat.gcd a b).divisors, (Nat.totient g : ℝ) := by
  exact_mod_cast (Nat.sum_totient (Nat.gcd a b)).symm

/-- `φ(n) ≤ n`. -/
lemma totient_le_self (n : ℕ) : (Nat.totient n : ℝ) ≤ (n : ℝ) := by
  unfold Nat.totient
  have h := Finset.card_filter_le (s := Finset.range n) (p := fun a => n.Coprime a)
  rw [Finset.card_range] at h
  exact_mod_cast h

/-- `∑_{g | n} f g = ∑_{g ∈ range(N+1)} (if g | n then f g else 0)` for `0 < n ≤ N`. -/
lemma sum_divisors_eq_filter {M : Type*} [AddCommMonoid M] (N n : ℕ) (hn : n ≤ N) (hn0 : 0 < n) (f : ℕ → M) :
    (∑ g ∈ n.divisors, f g) = ∑ g ∈ Finset.range (N + 1), (if g ∣ n then f g else 0) := by
  rw [← Finset.sum_filter]
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
  constructor
  · intro hg
    exact ⟨Nat.lt_succ_of_le (le_trans (Nat.le_of_dvd hn0 hg.1) hn), hg.1⟩
  · intro hg
    exact ⟨hg.2, ne_of_gt hn0⟩

/-- `0 < m/n` for `0 < n`, `n ∣ m`, `0 < m`. -/
lemma div_pos_of_dvd {m n : ℕ} (hn : 0 < n) (hdvd : n ∣ m) (hm : 0 < m) : 0 < m / n := by
  exact Nat.div_pos (Nat.le_of_dvd hm hdvd) hn

/-- `1 ≤ m/n` for `0 < n`, `n ∣ m`, `0 < m`. -/
lemma one_le_div_of_dvd {m n : ℕ} (hn : 0 < n) (hdvd : n ∣ m) (hm : 0 < m) : 1 ≤ m / n := by
  exact Nat.succ_le_iff.mpr (div_pos_of_dvd hn hdvd hm)

/-- `∑_{e<N, g|e+1} 1/(e+1) = ∑_{a'<N/g} 1/(g·(a'+1))`. -/
lemma sum_inv_dvd_succ (N g : ℕ) (hg : 0 < g) :
    (∑ e ∈ (Finset.range N).filter (fun e => g ∣ e + 1), (1 : ℝ) / ((e + 1 : ℕ) : ℝ)) =
      ∑ a' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (a' + 1) : ℕ) : ℝ) := by
  refine Finset.sum_bij (fun e _ => (e + 1) / g - 1) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_range] at he ⊢
    have hle : e + 1 ≤ N := by omega
    have hdiv : (e + 1) / g ≤ N / g := Nat.div_le_div_right hle
    have hdvd : g ∣ e + 1 := he.2
    have hpos : 0 < (e + 1) / g := div_pos_of_dvd hg hdvd (by omega : 0 < e + 1)
    have hsub : (e + 1) / g - 1 < (e + 1) / g := by omega
    exact lt_of_lt_of_le hsub hdiv
  · intro e₁ he₁ e₂ he₂ h
    simp only [Finset.mem_filter, Finset.mem_range] at he₁ he₂
    have hdvd₁ : g ∣ e₁ + 1 := he₁.2
    have hdvd₂ : g ∣ e₂ + 1 := he₂.2
    have h₁ : e₁ + 1 = g * ((e₁ + 1) / g) := (Nat.mul_div_cancel' hdvd₁).symm
    have h₂ : e₂ + 1 = g * ((e₂ + 1) / g) := (Nat.mul_div_cancel' hdvd₂).symm
    have hge₁ : 1 ≤ (e₁ + 1) / g := one_le_div_of_dvd hg hdvd₁ (by omega : 0 < e₁ + 1)
    have hge₂ : 1 ≤ (e₂ + 1) / g := one_le_div_of_dvd hg hdvd₂ (by omega : 0 < e₂ + 1)
    have hdiv : (e₁ + 1) / g = (e₂ + 1) / g := by
      rw [← Nat.sub_add_cancel hge₁, ← Nat.sub_add_cancel hge₂, h]
    have hsum : e₁ + 1 = e₂ + 1 := by
      rw [h₁, h₂, hdiv]
    omega
  · intro a' ha'
    simp only [Finset.mem_range] at ha'
    refine ⟨g * (a' + 1) - 1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · have ha'' : a' + 1 ≤ N / g := by omega
        have hle : g * (a' + 1) ≤ N := le_trans (Nat.mul_le_mul_left g ha'') (Nat.mul_div_le N g)
        have hpos : 0 < g * (a' + 1) := Nat.mul_pos hg (by omega : 0 < a' + 1)
        exact lt_of_lt_of_le (by omega : g * (a' + 1) - 1 < g * (a' + 1)) hle
      · have hpos : 0 < g * (a' + 1) := Nat.mul_pos hg (by omega : 0 < a' + 1)
        rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)]
        exact ⟨a' + 1, rfl⟩
    · rw [Nat.sub_add_cancel]
      · have hdiv : (g * (a' + 1)) / g = a' + 1 :=
          Nat.mul_left_cancel hg (Nat.mul_div_cancel' (Nat.dvd_mul_right g (a' + 1)))
        rw [hdiv]
        omega
      · have hpos : 0 < g * (a' + 1) := Nat.mul_pos hg (by omega : 0 < a' + 1)
        exact Nat.succ_le_of_lt hpos
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_range] at he
    have hdvd : g ∣ e + 1 := he.2
    have hdiv : g * ((e + 1) / g) = e + 1 := Nat.mul_div_cancel' hdvd
    have hge : 1 ≤ (e + 1) / g := one_le_div_of_dvd hg hdvd (by omega : 0 < e + 1)
    have hden : g * (((e + 1) / g - 1) + 1) = e + 1 := by
      rw [Nat.sub_add_cancel hge, hdiv]
    rw [hden]

/-- `∑_{a≤N} f a = ∑_{0<a≤N} f a` when `f 0 = 0`. -/
lemma sum_range_eq_filter_pos_of_zero {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) (h0 : f 0 = 0) :
    (∑ a ∈ Finset.range (N + 1), f a) = (∑ a ∈ (Finset.range (N + 1)).filter (fun a => 0 < a), f a) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun a => 0 < a)]
  have hneg : (∑ a ∈ (Finset.range (N + 1)).filter (fun a => ¬ 0 < a), f a) = 0 := by
    rw [show (Finset.range (N + 1)).filter (fun a => ¬ 0 < a) = {0} from by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_range]
      omega]
    rw [Finset.sum_singleton, h0]
  rw [hneg, add_zero]

/-- Inner reindexing: `∑_{e,f<N} (if g|e+1 ∧ g|f+1 then φ(g)/((e+1)(f+1)) else 0) = φ(g)·S·T`. -/
lemma sum_gcd_inner (N g : ℕ) :
    (∑ e ∈ Finset.range N, ∑ f ∈ Finset.range N,
      (if g ∣ e + 1 ∧ g ∣ f + 1 then (Nat.totient g : ℝ) / (((e + 1 : ℕ) : ℝ) * ((f + 1 : ℕ) : ℝ)) else 0)) =
    (Nat.totient g : ℝ) * (∑ a' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (a' + 1) : ℕ) : ℝ)) *
      (∑ b' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (b' + 1) : ℕ) : ℝ)) := by
  by_cases hg0 : g = 0
  · subst hg0
    simp [Nat.totient]
  · have hgpos : 0 < g := Nat.pos_of_ne_zero hg0
    have h1 : (∑ e ∈ Finset.range N, ∑ f ∈ Finset.range N,
        (if g ∣ e + 1 ∧ g ∣ f + 1 then (Nat.totient g : ℝ) / (((e + 1 : ℕ) : ℝ) * ((f + 1 : ℕ) : ℝ)) else 0)) =
      ∑ e ∈ Finset.range N, (if g ∣ e + 1 then
        (Nat.totient g : ℝ) / ((e + 1 : ℕ) : ℝ) *
          (∑ f ∈ (Finset.range N).filter (fun f => g ∣ f + 1), (1 : ℝ) / ((f + 1 : ℕ) : ℝ)) else 0) := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases hde : g ∣ e + 1
      · simp [hde]
        rw [← Finset.sum_filter]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f hf
        have hne : ((e + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hnf : ((f + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne, hnf]
      · simp [hde]
    calc
      (∑ e ∈ Finset.range N, ∑ f ∈ Finset.range N,
          (if g ∣ e + 1 ∧ g ∣ f + 1 then (Nat.totient g : ℝ) / (((e + 1 : ℕ) : ℝ) * ((f + 1 : ℕ) : ℝ)) else 0))
          = ∑ e ∈ Finset.range N, (if g ∣ e + 1 then
              (Nat.totient g : ℝ) / ((e + 1 : ℕ) : ℝ) *
                (∑ f ∈ (Finset.range N).filter (fun f => g ∣ f + 1), (1 : ℝ) / ((f + 1 : ℕ) : ℝ)) else 0) := h1
      _ = (Nat.totient g : ℝ) * (∑ a' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (a' + 1) : ℕ) : ℝ)) *
            (∑ b' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (b' + 1) : ℕ) : ℝ)) := by
              rw [← Finset.sum_filter]
              rw [show (∑ e ∈ (Finset.range N).filter (fun e => g ∣ e + 1),
                  (Nat.totient g : ℝ) / ((e + 1 : ℕ) : ℝ) *
                    (∑ f ∈ (Finset.range N).filter (fun f => g ∣ f + 1), (1 : ℝ) / ((f + 1 : ℕ) : ℝ))) =
                (Nat.totient g : ℝ) * (∑ e ∈ (Finset.range N).filter (fun e => g ∣ e + 1), (1 : ℝ) / ((e + 1 : ℕ) : ℝ)) *
                  (∑ f ∈ (Finset.range N).filter (fun f => g ∣ f + 1), (1 : ℝ) / ((f + 1 : ℕ) : ℝ)) from by
                rw [← Finset.sum_mul]
                rw [show (∑ e ∈ (Finset.range N).filter (fun e => g ∣ e + 1), (Nat.totient g : ℝ) / ((e + 1 : ℕ) : ℝ)) =
                    (Nat.totient g : ℝ) * (∑ e ∈ (Finset.range N).filter (fun e => g ∣ e + 1), (1 : ℝ) / ((e + 1 : ℕ) : ℝ)) from by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro e he
                  have hne : ((e + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                  field_simp [hne]]]
              rw [sum_inv_dvd_succ N g hgpos]

/-- `∑_{a,b≤N} ∑_{g|gcd(a,b)} φ(g)/(ab) = ∑_{g>0} φ(g)·(∑ 1/(g(a'+1)))²`. -/
lemma sum_gcd_div_reindex (N : ℕ) :
    (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      ∑ g ∈ (Nat.gcd a b).divisors, (Nat.totient g : ℝ) / ((a : ℝ) * (b : ℝ))) =
    (∑ g ∈ (Finset.range (N + 1)).filter (fun g => 0 < g),
      (Nat.totient g : ℝ) * (∑ a' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (a' + 1) : ℕ) : ℝ)) *
      (∑ b' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (b' + 1) : ℕ) : ℝ))) := by
  calc
    (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        ∑ g ∈ (Nat.gcd a b).divisors, (Nat.totient g : ℝ) / ((a : ℝ) * (b : ℝ)))
        = ∑ e ∈ Finset.range N, ∑ f ∈ Finset.range N,
            ∑ g ∈ (Nat.gcd (e + 1) (f + 1)).divisors, (Nat.totient g : ℝ) / (((e + 1 : ℕ) : ℝ) * ((f + 1 : ℕ) : ℝ)) := by
            rw [sum_range_eq_filter_pos_of_zero N (fun a => ∑ b ∈ Finset.range (N + 1), ∑ g ∈ (Nat.gcd a b).divisors, (Nat.totient g : ℝ) / ((a : ℝ) * (b : ℝ))) (by simp)]
            rw [sum_filter_pos_eq N (fun a => ∑ b ∈ Finset.range (N + 1), ∑ g ∈ (Nat.gcd a b).divisors, (Nat.totient g : ℝ) / ((a : ℝ) * (b : ℝ)))]
            apply Finset.sum_congr rfl
            intro e he
            rw [sum_range_eq_filter_pos_of_zero N (fun b => ∑ g ∈ (Nat.gcd (e + 1) b).divisors, (Nat.totient g : ℝ) / (((e + 1 : ℕ) : ℝ) * (b : ℝ))) (by simp)]
            rw [sum_filter_pos_eq N (fun b => ∑ g ∈ (Nat.gcd (e + 1) b).divisors, (Nat.totient g : ℝ) / (((e + 1 : ℕ) : ℝ) * (b : ℝ)))]
    _ = ∑ g ∈ (Finset.range (N + 1)).filter (fun g => 0 < g),
            (Nat.totient g : ℝ) * (∑ a' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (a' + 1) : ℕ) : ℝ)) *
            (∑ b' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (b' + 1) : ℕ) : ℝ)) := by
            rw [show (∑ e ∈ Finset.range N, ∑ f ∈ Finset.range N,
                ∑ g ∈ (Nat.gcd (e + 1) (f + 1)).divisors, (Nat.totient g : ℝ) / (((e + 1 : ℕ) : ℝ) * ((f + 1 : ℕ) : ℝ))) =
              ∑ g ∈ Finset.range (N + 1),
                (Nat.totient g : ℝ) * (∑ a' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (a' + 1) : ℕ) : ℝ)) *
                (∑ b' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (b' + 1) : ℕ) : ℝ)) from by
              calc
                (∑ e ∈ Finset.range N, ∑ f ∈ Finset.range N,
                    ∑ g ∈ (Nat.gcd (e + 1) (f + 1)).divisors, (Nat.totient g : ℝ) / (((e + 1 : ℕ) : ℝ) * ((f + 1 : ℕ) : ℝ)))
                    = ∑ e ∈ Finset.range N, ∑ f ∈ Finset.range N, ∑ g ∈ Finset.range (N + 1),
                        (if g ∣ e + 1 ∧ g ∣ f + 1 then (Nat.totient g : ℝ) / (((e + 1 : ℕ) : ℝ) * ((f + 1 : ℕ) : ℝ)) else 0) := by
                        apply Finset.sum_congr rfl
                        intro e he
                        apply Finset.sum_congr rfl
                        intro f hf
                        have hgd_le : Nat.gcd (e + 1) (f + 1) ≤ N := le_trans
                          (Nat.le_of_dvd (by omega : 0 < e + 1) (Nat.gcd_dvd_left (e + 1) (f + 1)))
                          (Nat.succ_le_iff.mpr (Finset.mem_range.mp he))
                        have hgd_pos : 0 < Nat.gcd (e + 1) (f + 1) := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left (e + 1) (f + 1)) (by omega : 0 < e + 1)
                        rw [sum_divisors_eq_filter N (Nat.gcd (e + 1) (f + 1)) hgd_le hgd_pos
                          (fun g => (Nat.totient g : ℝ) / (((e + 1 : ℕ) : ℝ) * ((f + 1 : ℕ) : ℝ)))]
                        apply Finset.sum_congr rfl
                        intro g hg
                        simp [Nat.dvd_gcd_iff]
                _ = ∑ g ∈ Finset.range (N + 1), ∑ e ∈ Finset.range N, ∑ f ∈ Finset.range N,
                        (if g ∣ e + 1 ∧ g ∣ f + 1 then (Nat.totient g : ℝ) / (((e + 1 : ℕ) : ℝ) * ((f + 1 : ℕ) : ℝ)) else 0) := by
                        let X : ℕ → ℕ → ℕ → ℝ := fun e f g => (if g ∣ e + 1 ∧ g ∣ f + 1 then (Nat.totient g : ℝ) / (((e + 1 : ℕ) : ℝ) * ((f + 1 : ℕ) : ℝ)) else 0)
                        rw [show (∑ e ∈ Finset.range N, ∑ f ∈ Finset.range N, ∑ g ∈ Finset.range (N + 1), X e f g) =
                            ∑ e ∈ Finset.range N, ∑ g ∈ Finset.range (N + 1), ∑ f ∈ Finset.range N, X e f g from by
                          apply Finset.sum_congr rfl
                          intro e he
                          rw [Finset.sum_comm]]
                        rw [Finset.sum_comm]
                _ = ∑ g ∈ Finset.range (N + 1),
                        (Nat.totient g : ℝ) * (∑ a' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (a' + 1) : ℕ) : ℝ)) *
                        (∑ b' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (b' + 1) : ℕ) : ℝ)) := by
                        apply Finset.sum_congr rfl
                        intro g hg
                        exact sum_gcd_inner N g]
            rw [sum_range_eq_filter_pos_of_zero N (fun g => (Nat.totient g : ℝ) * (∑ a' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (a' + 1) : ℕ) : ℝ)) * (∑ b' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (b' + 1) : ℕ) : ℝ))) (by simp [Nat.totient])]

/-- `∑_{a,b≤N} gcd(a,b)/(ab) ≤ (1+log(N+1))³`. -/
lemma sum_gcd_div_le (N : ℕ) :
    (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ))) ≤ (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 := by
  let H : ℝ := 1 + Real.log ((N + 1 : ℕ) : ℝ)
  have hnonneg : 0 ≤ H := by
    unfold H
    have hlog : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_nonneg (by norm_num : 1 ≤ ((N + 1 : ℕ) : ℝ))
    linarith
  have hS_le (g : ℕ) (hg0 : 0 < g) : (∑ a' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (a' + 1) : ℕ) : ℝ)) ≤ (1 / (g : ℝ)) * H := by
    have hgpos : 0 < (g : ℝ) := by exact_mod_cast hg0
    calc
      (∑ a' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (a' + 1) : ℕ) : ℝ))
          = (1 / (g : ℝ)) * (∑ a' ∈ Finset.range (N / g), (1 : ℝ) / ((a' + 1 : ℕ) : ℝ)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro a' ha'
              have h1 : ((a' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              rw [Nat.cast_mul]
              field_simp [hgpos.ne', h1]
      _ ≤ (1 / (g : ℝ)) * H := by
              apply mul_le_mul_of_nonneg_left
              · have hsubset : Finset.range (N / g) ⊆ Finset.range (N + 1) := by
                  intro x hx
                  simp [Finset.mem_range] at hx ⊢
                  have hdiv : N / g ≤ N := Nat.div_le_self N g
                  omega
                have hle : (∑ a' ∈ Finset.range (N / g), (1 : ℝ) / ((a' + 1 : ℕ) : ℝ)) ≤
                    (∑ a' ∈ Finset.range (N + 1), (1 : ℝ) / ((a' + 1 : ℕ) : ℝ)) := by
                  exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by intro x hx hx'; positivity)
                exact le_trans hle (harmonic_le N)
              · positivity
  calc
    (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)))
        = ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
            ∑ g ∈ (Nat.gcd a b).divisors, (Nat.totient g : ℝ) / ((a : ℝ) * (b : ℝ)) := by
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro b hb
            rw [gcd_eq_sum_totient a b, Finset.sum_div]
    _ = ∑ g ∈ (Finset.range (N + 1)).filter (fun g => 0 < g),
            (Nat.totient g : ℝ) * (∑ a' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (a' + 1) : ℕ) : ℝ)) *
            (∑ b' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (b' + 1) : ℕ) : ℝ)) := sum_gcd_div_reindex N
    _ ≤ ∑ g ∈ (Finset.range (N + 1)).filter (fun g => 0 < g),
            (Nat.totient g : ℝ) / (g : ℝ) ^ 2 * H * H := by
            apply Finset.sum_le_sum
            intro g hg
            have hg0 : 0 < g := (Finset.mem_filter.mp hg).2
            have hgpos : 0 < (g : ℝ) := by exact_mod_cast hg0
            have hS : (∑ a' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (a' + 1) : ℕ) : ℝ)) ≤ (1 / (g : ℝ)) * H := hS_le g hg0
            have hT : (∑ b' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (b' + 1) : ℕ) : ℝ)) ≤ (1 / (g : ℝ)) * H := hS_le g hg0
            have hφ : 0 ≤ (Nat.totient g : ℝ) := by positivity
            have hST : (∑ a' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (a' + 1) : ℕ) : ℝ)) *
                  (∑ b' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (b' + 1) : ℕ) : ℝ)) ≤
                  ((1 / (g : ℝ)) * H) * ((1 / (g : ℝ)) * H) := by
              apply mul_le_mul hS hT (by positivity) (by positivity)
            calc
              (Nat.totient g : ℝ) * (∑ a' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (a' + 1) : ℕ) : ℝ)) *
                  (∑ b' ∈ Finset.range (N / g), (1 : ℝ) / ((g * (b' + 1) : ℕ) : ℝ))
                  ≤ (Nat.totient g : ℝ) * (((1 / (g : ℝ)) * H) * ((1 / (g : ℝ)) * H)) := by
                      rw [mul_assoc]
                      exact mul_le_mul_of_nonneg_left hST hφ
              _ = (Nat.totient g : ℝ) / (g : ℝ) ^ 2 * H * H := by
                      field_simp [hgpos.ne']
    _ ≤ ∑ g ∈ (Finset.range (N + 1)).filter (fun g => 0 < g), (1 : ℝ) / (g : ℝ) * H * H := by
            apply Finset.sum_le_sum
            intro g hg
            have hgpos : 0 < (g : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hg).2
            have ht : (Nat.totient g : ℝ) ≤ (g : ℝ) := totient_le_self g
            apply mul_le_mul_of_nonneg_right
            · apply mul_le_mul_of_nonneg_right
              · rw [div_le_div_iff₀ (sq_pos_of_pos hgpos) hgpos]
                nlinarith [ht]
              · exact hnonneg
            · exact hnonneg
    _ ≤ H ^ 3 := by
            rw [sum_filter_pos_eq N (fun g => (1 : ℝ) / (g : ℝ) * H * H)]
            have hle : (∑ g ∈ Finset.range N, (1 : ℝ) / ((g + 1 : ℕ) : ℝ)) ≤ H := by
              have hsubset : Finset.range N ⊆ Finset.range (N + 1) := by
                intro x hx
                simp [Finset.mem_range] at hx ⊢
                omega
              have hs : (∑ g ∈ Finset.range N, (1 : ℝ) / ((g + 1 : ℕ) : ℝ)) ≤
                  (∑ g ∈ Finset.range (N + 1), (1 : ℝ) / ((g + 1 : ℕ) : ℝ)) := by
                exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by intro x hx hx'; positivity)
              exact le_trans hs (harmonic_le N)
            calc
              (∑ g ∈ Finset.range N, (1 : ℝ) / ((g + 1 : ℕ) : ℝ) * H * H)
                  = (∑ g ∈ Finset.range N, (1 : ℝ) / ((g + 1 : ℕ) : ℝ)) * (H * H) := by
                    simp [Finset.mul_sum, mul_left_comm, mul_comm]
              _ ≤ H * (H * H) := by
                    apply mul_le_mul_of_nonneg_right hle (mul_nonneg hnonneg hnonneg)
              _ = H ^ 3 := by ring

/-- `#{0 < n ≤ N : m | n} = N/m`. -/
lemma card_range_filter_dvd_pos (N m : ℕ) (hm : 0 < m) :
    ((Finset.range (N + 1)).filter (fun n => 0 < n ∧ m ∣ n)).card = N / m := by
  have hsum : (∑ n ∈ (Finset.range (N + 1)).filter (fun n => 0 < n ∧ m ∣ n), (1 : ℕ)) =
      ∑ k ∈ Finset.range (N / m), (1 : ℕ) := by
    refine Finset.sum_bij (fun n _ => n / m - 1) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_range]
      have hdvd : m ∣ n := hn.2.2
      have hge : 1 ≤ n / m := one_le_div_of_dvd hm hdvd hn.2.1
      have hle : n ≤ N := Nat.lt_succ_iff.mp hn.1
      have hdiv : n / m ≤ N / m := Nat.div_le_div_right hle
      omega
    · intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
      have hdvd₁ : m ∣ n₁ := hn₁.2.2
      have hdvd₂ : m ∣ n₂ := hn₂.2.2
      have h₁ : n₁ = m * (n₁ / m) := (Nat.mul_div_cancel' hdvd₁).symm
      have h₂ : n₂ = m * (n₂ / m) := (Nat.mul_div_cancel' hdvd₂).symm
      have hge₁ : 1 ≤ n₁ / m := one_le_div_of_dvd hm hdvd₁ hn₁.2.1
      have hge₂ : 1 ≤ n₂ / m := one_le_div_of_dvd hm hdvd₂ hn₂.2.1
      have hdiv : n₁ / m = n₂ / m := by
        rw [← Nat.sub_add_cancel hge₁, ← Nat.sub_add_cancel hge₂, h]
      rw [h₁, h₂, hdiv]
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨m * (k + 1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        have hle : m * (k + 1) ≤ N := le_trans (Nat.mul_le_mul_left m (Nat.succ_le_iff.mpr hk)) (Nat.mul_div_le N m)
        exact ⟨by omega, ⟨Nat.mul_pos hm (by omega : 0 < k + 1), ⟨k + 1, rfl⟩⟩⟩
      · have hdiv : (m * (k + 1)) / m = k + 1 := Nat.mul_left_cancel hm (Nat.mul_div_cancel' (Nat.dvd_mul_right m (k + 1)))
        rw [hdiv]
        simp
    · intro n hn
      rfl
  calc
    ((Finset.range (N + 1)).filter (fun n => 0 < n ∧ m ∣ n)).card
        = ∑ n ∈ (Finset.range (N + 1)).filter (fun n => 0 < n ∧ m ∣ n), (1 : ℕ) :=
            Finset.card_eq_sum_ones (s := (Finset.range (N + 1)).filter (fun n => 0 < n ∧ m ∣ n))
    _ = N / m := by
            rw [hsum]
            simp

/-- `b | a·m ↔ b/gcd(a,b) | m` (for `0 < a`). -/
lemma dvd_mul_iff_dvd_div_gcd (a b m : ℕ) (ha : 0 < a) :
    b ∣ a * m ↔ b / Nat.gcd a b ∣ m := by
  have hgpos : 0 < Nat.gcd a b := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left a b) ha
  have hlcm : Nat.lcm a b = a * (b / Nat.gcd a b) := by
    have hgl : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
    have hdiv : Nat.lcm a b = a * b / Nat.gcd a b := by
      rw [← hgl]
      exact (Nat.mul_left_cancel hgpos (Nat.mul_div_cancel' (Nat.dvd_mul_right (Nat.gcd a b) (Nat.lcm a b)))).symm
    rw [hdiv, Nat.mul_div_assoc a (Nat.gcd_dvd_right a b)]
  calc
    b ∣ a * m
        ↔ Nat.lcm a b ∣ a * m := by
            exact ⟨fun h => Nat.lcm_dvd_iff.mpr ⟨Nat.dvd_mul_right a m, h⟩, fun h => (Nat.lcm_dvd_iff.mp h).2⟩
    _ ↔ a * (b / Nat.gcd a b) ∣ a * m := by rw [hlcm]
    _ ↔ b / Nat.gcd a b ∣ m := by
            rw [mul_dvd_mul_iff_left (ne_of_gt ha)]

/-- `∑ τ(n)² = ∑_{a>0} ∑_{m>0} τ(a·m)` (via `sum_divisors_swap`). -/
lemma sum_tau_sq_swap (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), ((n.divisors.card : ℕ) : ℝ) ^ 2) =
      ∑ a ∈ (Finset.range (N + 1)).filter (fun a => 0 < a), ∑ m ∈ (Finset.range (N / a + 1)).filter (fun m => 0 < m),
        ∑ b ∈ (a * m).divisors, (1 : ℝ) := by
  calc
    (∑ n ∈ Finset.range (N + 1), ((n.divisors.card : ℕ) : ℝ) ^ 2)
        = ∑ n ∈ Finset.range (N + 1), ∑ a ∈ n.divisors, ∑ b ∈ n.divisors, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro n hn
            simp [pow_two, Nat.cast_mul, Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ n ∈ Finset.range (N + 1), ∑ a ∈ n.divisors, ∑ b ∈ (a * (n / a)).divisors, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro n hn
            apply Finset.sum_congr rfl
            intro a ha
            rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1]
    _ = ∑ a ∈ (Finset.range (N + 1)).filter (fun a => 0 < a), ∑ m ∈ (Finset.range (N / a + 1)).filter (fun m => 0 < m),
          ∑ b ∈ (a * m).divisors, (1 : ℝ) := by
            rw [sum_divisors_swap N (fun a m => ∑ b ∈ (a * m).divisors, (1 : ℝ))]

/-- Per-a bound: `∑_{m>0} τ(a·m) ≤ N·∑_b gcd(a,b)/(a·b)`. -/
lemma sum_tau_sq_inner_le (N a : ℕ) (ha : 0 < a) :
    (∑ m ∈ (Finset.range (N / a + 1)).filter (fun m => 0 < m), ∑ b ∈ (a * m).divisors, (1 : ℝ)) ≤
      (N : ℝ) * ∑ b ∈ Finset.range (N + 1), (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
  have hcount_le (b : ℕ) : (∑ m ∈ (Finset.range (N / a + 1)).filter (fun m => 0 < m), (if b ∣ a * m then (1 : ℝ) else 0)) ≤
      (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
    by_cases hb0 : b = 0
    · subst hb0
      have hsum : (∑ m ∈ (Finset.range (N / a + 1)).filter (fun m => 0 < m), (if 0 ∣ a * m then (1 : ℝ) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        have hpos : 0 < m := (Finset.mem_filter.mp hm).2
        have hne : a * m ≠ 0 := Nat.mul_ne_zero (ne_of_gt ha) (ne_of_gt hpos)
        simp [zero_dvd_iff, hne]
      rw [hsum, Nat.gcd_zero_right]
      simp
    · have hgcdpos : 0 < Nat.gcd a b := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left a b) ha
      have hbgpos : 0 < b / Nat.gcd a b := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) (Nat.gcd_dvd_right a b)) hgcdpos
      have hcard : ((Finset.range (N / a + 1)).filter (fun m => 0 < m ∧ b ∣ a * m)).card = N / a / (b / Nat.gcd a b) := by
        rw [show (Finset.range (N / a + 1)).filter (fun m => 0 < m ∧ b ∣ a * m) =
            (Finset.range (N / a + 1)).filter (fun m => 0 < m ∧ b / Nat.gcd a b ∣ m) from by
          ext m
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · intro hm
            exact ⟨hm.1, ⟨hm.2.1, (dvd_mul_iff_dvd_div_gcd a b m ha).mp hm.2.2⟩⟩
          · intro hm
            exact ⟨hm.1, ⟨hm.2.1, (dvd_mul_iff_dvd_div_gcd a b m ha).mpr hm.2.2⟩⟩]
        exact card_range_filter_dvd_pos (N / a) (b / Nat.gcd a b) hbgpos
      have hcount : (∑ m ∈ (Finset.range (N / a + 1)).filter (fun m => 0 < m), (if b ∣ a * m then (1 : ℝ) else 0)) =
          ((N / a / (b / Nat.gcd a b) : ℕ) : ℝ) := by
        calc
          (∑ m ∈ (Finset.range (N / a + 1)).filter (fun m => 0 < m), (if b ∣ a * m then (1 : ℝ) else 0))
              = ∑ m ∈ (Finset.range (N / a + 1)).filter (fun m => 0 < m ∧ b ∣ a * m), (1 : ℝ) := by
                  simpa [Finset.filter_filter] using (Finset.sum_filter (s := (Finset.range (N / a + 1)).filter (fun m => 0 < m)) (p := fun m => b ∣ a * m) (f := fun m => (1 : ℝ))).symm
          _ = (((Finset.range (N / a + 1)).filter (fun m => 0 < m ∧ b ∣ a * m)).card : ℝ) := by
                  simp [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = ((N / a / (b / Nat.gcd a b) : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [hcount]
      calc
        ((N / a / (b / Nat.gcd a b) : ℕ) : ℝ)
            ≤ ((N / a : ℕ) : ℝ) / ((b / Nat.gcd a b : ℕ) : ℝ) := Nat.cast_div_le
        _ ≤ ((N : ℝ) / (a : ℝ)) / ((b / Nat.gcd a b : ℕ) : ℝ) := by
            exact div_le_div_of_nonneg_right Nat.cast_div_le (by positivity)
        _ = (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
            have haℝ : (a : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast ha)
            have hbℝ : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
            have hgℝ : (Nat.gcd a b : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hgcdpos)
            have hbg_cast : ((b / Nat.gcd a b : ℕ) : ℝ) = (b : ℝ) / (Nat.gcd a b : ℝ) := by
              rw [eq_div_iff hgℝ, mul_comm]
              exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b))
            rw [hbg_cast]
            field_simp [haℝ, hbℝ, hgℝ]
  calc
    (∑ m ∈ (Finset.range (N / a + 1)).filter (fun m => 0 < m), ∑ b ∈ (a * m).divisors, (1 : ℝ))
        = ∑ b ∈ Finset.range (N + 1), ∑ m ∈ (Finset.range (N / a + 1)).filter (fun m => 0 < m), (if b ∣ a * m then (1 : ℝ) else 0) := by
            rw [show (∑ m ∈ (Finset.range (N / a + 1)).filter (fun m => 0 < m), ∑ b ∈ (a * m).divisors, (1 : ℝ)) =
                ∑ m ∈ (Finset.range (N / a + 1)).filter (fun m => 0 < m), ∑ b ∈ Finset.range (N + 1), (if b ∣ a * m then (1 : ℝ) else 0) from by
              apply Finset.sum_congr rfl
              intro m hm
              have hle : a * m ≤ N := by
                have hmle : m ≤ N / a := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
                exact le_trans (Nat.mul_le_mul_left a hmle) (Nat.mul_div_le N a)
              have hpos : 0 < a * m := Nat.mul_pos ha (Finset.mem_filter.mp hm).2
              rw [sum_divisors_eq_filter N (a * m) hle hpos (fun b => (1 : ℝ))]]
            rw [Finset.sum_comm]
    _ ≤ (N : ℝ) * ∑ b ∈ Finset.range (N + 1), (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro b hb
            simpa [mul_div_assoc] using hcount_le b

/-- Second moment: `∑_{n≤N} τ(n)² ≤ N(1+log(N+1))³`. -/
lemma sum_tau_sq_le (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), ((n.divisors.card : ℕ) : ℝ) ^ 2) ≤ (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 := by
  calc
    (∑ n ∈ Finset.range (N + 1), ((n.divisors.card : ℕ) : ℝ) ^ 2)
        = ∑ a ∈ (Finset.range (N + 1)).filter (fun a => 0 < a), ∑ m ∈ (Finset.range (N / a + 1)).filter (fun m => 0 < m),
            ∑ b ∈ (a * m).divisors, (1 : ℝ) := sum_tau_sq_swap N
    _ ≤ (N : ℝ) * ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
            rw [← sum_range_eq_filter_pos_of_zero N (fun a => ∑ m ∈ (Finset.range (N / a + 1)).filter (fun m => 0 < m), ∑ b ∈ (a * m).divisors, (1 : ℝ)) (by simp)]
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro a ha
            by_cases ha0 : 0 < a
            · exact sum_tau_sq_inner_le N a ha0
            · have ha0' : a = 0 := Nat.eq_zero_of_not_pos ha0
              subst ha0'
              simp
    _ ≤ (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 := by
            exact mul_le_mul_of_nonneg_left (sum_gcd_div_le N) (by positivity)

/-- `‖e x‖ = 1`. -/
lemma norm_e_eq_one (x : ℝ) : ‖e x‖ = 1 := by
  rw [e]
  rw [show (2 * Real.pi * Complex.I * x) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I from by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

/-- `|∑_{i=1}^{j} sin(iθ)| ≤ 1/|sin(θ/2)|` for `0 < θ < 2π` (geometric-sum bound,
    via the telescoping identity `2 sin(θ/2) sin(iθ) = cos((i−½)θ) − cos((i+½)θ)`). -/
lemma abs_sum_sin_le (j : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθ2 : θ < 2 * Real.pi) :
    |∑ i ∈ Finset.range j, Real.sin (((i + 1 : ℕ) : ℝ) * θ)| ≤ 1 / |Real.sin (θ / 2)| := by
  have hhalf_pos : 0 < θ / 2 := by linarith
  have hhalf_lt : θ / 2 < Real.pi := by nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt
  have hsin_abs : |Real.sin (θ / 2)| = Real.sin (θ / 2) := abs_of_pos hsin_pos
  have htele : 2 * Real.sin (θ / 2) * (∑ i ∈ Finset.range j, Real.sin (((i + 1 : ℕ) : ℝ) * θ))
      = Real.cos (θ / 2) - Real.cos (((j : ℝ) + 1 / 2) * θ) := by
    rw [Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range j,
        2 * Real.sin (θ / 2) * Real.sin (((i + 1 : ℕ) : ℝ) * θ)
          = Real.cos ((((i : ℝ)) + 1 / 2) * θ) - Real.cos ((((i : ℝ)) + 3 / 2) * θ) := by
      intro i hi
      have h := Real.cos_sub_cos ((((i : ℝ)) + 1 / 2) * θ) ((((i : ℝ)) + 3 / 2) * θ)
      rw [show ((((i : ℝ)) + 1 / 2) * θ + (((i : ℝ)) + 3 / 2) * θ) / 2 = (((i : ℝ)) + 1) * θ from by ring,
          show ((((i : ℝ)) + 1 / 2) * θ - (((i : ℝ)) + 3 / 2) * θ) / 2 = -(θ / 2) from by ring,
          Real.sin_neg] at h
      calc 2 * Real.sin (θ / 2) * Real.sin (((i + 1 : ℕ) : ℝ) * θ)
          = 2 * Real.sin (θ / 2) * Real.sin ((↑i + 1) * θ) := by push_cast; ring
        _ = -2 * Real.sin ((↑i + 1) * θ) * -Real.sin (θ / 2) := by ring
        _ = Real.cos ((((i : ℝ)) + 1 / 2) * θ) - Real.cos ((((i : ℝ)) + 3 / 2) * θ) := h.symm
    rw [Finset.sum_congr rfl hterm]
    have hshift : (∑ i ∈ Finset.range j, (Real.cos ((((i : ℝ)) + 1 / 2) * θ) - Real.cos ((((i : ℝ)) + 3 / 2) * θ)))
        = Real.cos ((1 / 2 : ℝ) * θ) - Real.cos (((j : ℝ) + 1 / 2) * θ) := by
      rw [Finset.sum_sub_distrib]
      have hf : (∑ i ∈ Finset.range j, Real.cos ((((i : ℝ)) + 3 / 2) * θ))
          = (∑ i ∈ Finset.range j, Real.cos (((((i + 1 : ℕ)) : ℝ) + 1 / 2) * θ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1; push_cast; ring
      rw [hf]
      have := Finset.sum_range_sub' (fun i : ℕ => Real.cos ((((i : ℝ)) + 1 / 2) * θ)) j
      simpa using this
    rw [hshift]
    ring
  have h1 : |2 * Real.sin (θ / 2) * (∑ i ∈ Finset.range j, Real.sin (((i + 1 : ℕ) : ℝ) * θ))| ≤ 2 := by
    rw [htele]
    calc |Real.cos (θ / 2) - Real.cos (((j : ℝ) + 1 / 2) * θ)|
        ≤ |Real.cos (θ / 2)| + |Real.cos (((j : ℝ) + 1 / 2) * θ)| := by
          simpa using abs_sub_le (Real.cos (θ / 2)) 0 (Real.cos (((j : ℝ) + 1 / 2) * θ))
      _ ≤ 1 + 1 := by
          have hb := Real.abs_cos_le_one
          nlinarith [hb (θ / 2), hb (((j : ℝ) + 1 / 2) * θ)]
      _ = 2 := by norm_num
  rw [show 2 * Real.sin (θ / 2) * (∑ i ∈ Finset.range j, Real.sin (((i + 1 : ℕ) : ℝ) * θ))
      = (2 * Real.sin (θ / 2)) * (∑ i ∈ Finset.range j, Real.sin (((i + 1 : ℕ) : ℝ) * θ)) from rfl,
      abs_mul, abs_of_pos (by linarith : (0:ℝ) < 2 * Real.sin (θ / 2))] at h1
  rw [hsin_abs, le_div_iff₀ (by linarith : (0:ℝ) < Real.sin (θ / 2))]
  nlinarith [h1]


/-! ## Moved in from Ch16: complex-valued κ coefficients (needed by the Ch15 spectral representation; MOVE) -/

/-- The complex minor-arc Fourier coefficient `κ(k) = ∫_m e(kα) dα` (Theorem 16.2's κ, before the
    real-part reduction of Theorem 17.1). -/
noncomputable def kappaComplex (N : ℕ) (k : ℤ) : ℂ :=
  ∫ α in minorArcs N, e ((k : ℝ) * α)

/-- The real part of `kappaComplex` equals the real number `kappa` -/
lemma kappaComplex_re (N : ℕ) (k : ℤ) : (kappaComplex N k).re = kappa N k := by
  unfold kappaComplex kappa
  have hfin : MeasureTheory.volume (minorArcs N) < ⊤ := by
    calc MeasureTheory.volume (minorArcs N) ≤ MeasureTheory.volume (Set.Icc (0:ℝ) 1) := MeasureTheory.measure_mono (fun x hx => ⟨hx.1.1, hx.1.2⟩)
      _ < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hcont : Continuous (fun α : ℝ => e ((k:ℝ)*α)) := by unfold e; fun_prop
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun α : ℝ => e ((k:ℝ)*α)) (MeasureTheory.volume.restrict (minorArcs N)) :=
    hcont.aestronglyMeasurable
  have hb : ∀ᵐ α ∂(MeasureTheory.volume.restrict (minorArcs N)), ‖e ((k:ℝ)*α)‖ ≤ 1 := by
    filter_upwards with α
    rw [e_norm]
  have hint : MeasureTheory.IntegrableOn (fun α : ℝ => e ((k:ℝ)*α)) (minorArcs N) :=
    MeasureTheory.IntegrableOn.of_bound hfin hmeas 1 hb
  have h := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint
  calc (∫ α in minorArcs N, e ((k:ℝ)*α)).re
      = Complex.reCLM (∫ α in minorArcs N, e ((k:ℝ)*α)) := by rw [Complex.reCLM_apply]
    _ = ∫ α in minorArcs N, Complex.reCLM (e ((k:ℝ)*α)) := h.symm
    _ = ∫ α in minorArcs N, (e ((k:ℝ)*α)).re := by simp only [Complex.reCLM_apply]


/-! ## rConv11 is real -/

/-- The modulus of `κ_complex` is ≤ 1 -/
lemma norm_kappaComplex_le_one (N : ℕ) (k : ℤ) : ‖kappaComplex N k‖ ≤ 1 := by
  unfold kappaComplex
  have hfin : MeasureTheory.volume (minorArcs N) < ⊤ := by
    calc MeasureTheory.volume (minorArcs N) ≤ MeasureTheory.volume (Set.Icc (0:ℝ) 1) :=
          MeasureTheory.measure_mono (fun x hx => ⟨hx.1.1, hx.1.2⟩)
      _ < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hcont : Continuous (fun α : ℝ => e ((k:ℝ)*α)) := by unfold e; fun_prop
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun α : ℝ => e ((k:ℝ)*α)) (MeasureTheory.volume.restrict (minorArcs N)) :=
    hcont.aestronglyMeasurable
  have hb : ∀ᵐ α ∂(MeasureTheory.volume.restrict (minorArcs N)), ‖e ((k:ℝ)*α)‖ ≤ 1 := by
    filter_upwards with α
    rw [e_norm]
  have hint : MeasureTheory.IntegrableOn (fun α : ℝ => e ((k:ℝ)*α)) (minorArcs N) :=
    MeasureTheory.IntegrableOn.of_bound hfin hmeas 1 hb
  have hint1 : MeasureTheory.IntegrableOn (fun _ : ℝ => (1:ℝ)) (minorArcs N) :=
    MeasureTheory.integrableOn_const (ne_of_lt hfin)
  calc ‖∫ α in minorArcs N, e ((k:ℝ)*α)‖
      ≤ ∫ α in minorArcs N, ‖e ((k:ℝ)*α)‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ _α in minorArcs N, (1:ℝ) := by
        apply MeasureTheory.integral_mono_ae (hint.norm) hint1
        · filter_upwards with α
          rw [e_norm]
    _ = (MeasureTheory.volume (minorArcs N)).toReal := by rw [MeasureTheory.integral_const]; simp [MeasureTheory.measureReal_def]
    _ ≤ 1 := by
        rw [← ENNReal.toReal_one]
        apply ENNReal.toReal_mono ENNReal.one_ne_top
        calc MeasureTheory.volume (minorArcs N) ≤ MeasureTheory.volume (Set.Icc (0:ℝ) 1) :=
              MeasureTheory.measure_mono (fun x hx => ⟨hx.1.1, hx.1.2⟩)
          _ = 1 := by rw [Real.volume_Icc]; norm_num




/-! ## Scaled two-frequency convolution integral (Step A tool) -/


/-! ## Moved in from Ch16: exponential-sum convolution (core of the spectral representation; MOVE) -/

/-- The square `[0,N]²` partitions into antidiagonals `m+n=k` (`0 ≤ k ≤ 2N`). This is the
    reindexing at the heart of the spectral representation (Theorem 16.2). -/
lemma sum_sq_eq_sum_antidiagonal (N : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ p ∈ (Finset.range (N+1)) ×ˢ (Finset.range (N+1)), f p.1 p.2) =
      ∑ p ∈ ((Finset.range (2*N+1)) ×ˢ (Finset.range (N+1))).filter (fun q => q.2 ≤ q.1 ∧ q.1 - q.2 ≤ N),
        f p.2 (p.1 - p.2) := by
  refine Finset.sum_bij (fun x _ => (x.1 + x.2, x.1)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · constructor
      · omega
      · exact hx.1
    · exact ⟨by omega, by omega⟩
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [Prod.mk.injEq] at h
    have hm : x₁.1 = x₂.1 := h.2
    have hn : x₁.2 = x₂.2 := by omega
    ext <;> simp [hm, hn]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy
    refine ⟨(y.2, y.1 - y.2), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      constructor
      · exact hy.1.2
      · exact Nat.le_of_lt_succ (by omega)
    · ext
      · rw [Nat.add_comm, Nat.sub_add_cancel hy.2.1]
      · rfl
  · intro x hx
    simp

/-- The per-term character identity for the spectral reindexing: combining the three `e` factors. -/
lemma exp_sum_term (N : ℕ) (a b : ℕ → ℂ) (α : ℝ) (m n : ℕ) :
    (a m * e (α * (m : ℝ))) * (b n * e (α * (n : ℝ))) * e (-((N : ℝ) * α)) =
      a m * b n * e (α * ((m + n : ℕ) : ℝ) - (N : ℝ) * α) := by
  calc
    (a m * e (α * (m : ℝ))) * (b n * e (α * (n : ℝ))) * e (-((N : ℝ) * α))
        = a m * b n * (e (α * (m : ℝ)) * e (α * (n : ℝ))) * e (-((N : ℝ) * α)) := by ring
    _ = a m * b n * e (α * (m : ℝ) + α * (n : ℝ)) * e (-((N : ℝ) * α)) := by rw [e_add]
    _ = a m * b n * (e (α * (m : ℝ) + α * (n : ℝ)) * e (-((N : ℝ) * α))) := by rw [mul_assoc]
    _ = a m * b n * e (α * (m : ℝ) + α * (n : ℝ) - (N : ℝ) * α) := by
        rw [e_add]
        ring_nf
    _ = a m * b n * e (α * ((m + n : ℕ) : ℝ) - (N : ℝ) * α) := by
        apply congr_arg (fun z : ℝ => a m * b n * e z)
        rw [Nat.cast_add]
        ring

/-- The spectral reindexing (Theorem 16.2's core): `F·E·e(-Nα) = ∑_k (∑_{m+n=k} a_m b_n) e((k-N)α)`. -/
lemma exp_sum_convolution (N : ℕ) (a b : ℕ → ℂ) (α : ℝ) :
    (∑ m ∈ Finset.range (N+1), a m * e (α * (m : ℝ))) *
      (∑ n ∈ Finset.range (N+1), b n * e (α * (n : ℝ))) * e (-((N : ℝ) * α)) =
      ∑ p ∈ ((Finset.range (2*N+1)) ×ˢ (Finset.range (N+1))).filter (fun q => q.2 ≤ q.1 ∧ q.1 - q.2 ≤ N),
        a p.2 * b (p.1 - p.2) * e (α * (p.1 : ℝ) - (N : ℝ) * α) := by
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_product']
  simp_rw [exp_sum_term N a b α]
  rw [sum_sq_eq_sum_antidiagonal N (fun m n => a m * b n * e (α * ((m + n : ℕ) : ℝ) - (N : ℝ) * α))]
  apply Finset.sum_congr rfl
  intro p hp
  congr 3
  rw [Nat.add_comm, Nat.sub_add_cancel]
  exact (Finset.mem_filter.mp hp).2.1
