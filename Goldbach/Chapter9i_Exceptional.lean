import Goldbach.Chapter8b_GaussConj
import Goldbach.Chapter9_PNTSmoothApproximation
import Goldbach.Literature
import Goldbach.Chapter9h_TchiClean

/-!
# Chapter 9i: Siegel exceptional-character branch (original Remark 3.8)

For at most one Siegel exceptional character `χ₁ (mod q₁)`, use **Siegel–Walfisz** to give decaying bounds for `ψ_{χ₁}`
and `T_{χ₁}`. This file first establishes the character-side lemmas.
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

set_option maxHeartbeats 1600000

noncomputable section

namespace Goldbach.CharBound

/-- `chiValue q i` is `q`-periodic: `chiValue q i (n + q) = chiValue q i n`. -/
lemma chiValue_periodic (q i n : ℕ) : chiValue q i (n + q) = chiValue q i n := by
  by_cases hq0 : q = 0
  · rw [hq0, Nat.add_zero]
  · have hq : 0 < q := Nat.pos_of_ne_zero hq0
    haveI : NeZero q := ⟨hq0⟩
    rw [chiValue_eq_chiChar q i (n + q) hq, chiValue_eq_chiChar q i n hq]
    congr 1
    rw [Nat.cast_add]
    simp [ZMod.natCast_self]

/-- `Σ_{a<q} f(a) = Σ_{x : ZMod q} f x` (`[NeZero q]`). -/
lemma sum_range_zmod {α : Type*} [AddCommMonoid α] (q : ℕ) [NeZero q] (f : ZMod q → α) :
    (∑ a ∈ Finset.range q, f (a : ZMod q)) = ∑ x : ZMod q, f x := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  refine Finset.sum_bij (fun a _ => (a : ZMod q)) ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_univ _
  · intro a1 ha1 a2 ha2 h
    rw [Finset.mem_range] at ha1 ha2
    have hmod : a1 ≡ a2 [MOD q] := (ZMod.natCast_eq_natCast_iff a1 a2 q).mp h
    exact Nat.ModEq.eq_of_lt_of_lt hmod ha1 ha2
  · intro x _
    refine ⟨x.val, ?_, ?_⟩
    · rw [Finset.mem_range]; exact ZMod.val_lt x
    · exact ZMod.natCast_zmod_val x
  · intro a ha
    rfl

/-- `chiChar q (principalCharLabel q) = 1`. -/
lemma chiChar_principal_eq_one (q : ℕ) (hq : 0 < q) :
    chiChar q (principalCharLabel q) = (1 : MulChar (ZMod q) ℂ) := by
  haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  apply MulChar.ext'
  intro x
  have hx : chiValue q (principalCharLabel q) x.val = chiChar q (principalCharLabel q) x := by
    rw [chiValue_eq_chiChar q (principalCharLabel q) x.val hq, ZMod.natCast_zmod_val]
  rw [← hx, chiValue_principal q x.val hq]
  rw [ZMod.natCast_zmod_val]

/-- `chiChar` is injective on `charIndexSet q`. -/
lemma chiChar_injective_on (q : ℕ) (hq : 0 < q) :
    ∀ i j, i ∈ charIndexSet q → j ∈ charIndexSet q → chiChar q i = chiChar q j → i = j := by
  intro i j hi hj heq
  haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  simp only [charIndexSet, Finset.mem_range] at hi hj
  have hqne : q ≠ 0 := Nat.ne_of_gt hq
  have hφ : Fintype.card (MulChar (ZMod q) ℂ) = Nat.totient q := by
    rw [← Nat.card_eq_fintype_card]
    exact card_mulChar_eq_totient q
  rw [← hφ] at hi hj
  have heq' : (Fintype.equivFin (MulChar (ZMod q) ℂ)).symm
        ⟨i % Fintype.card (MulChar (ZMod q) ℂ), Nat.mod_lt _ Fintype.card_pos⟩
      = (Fintype.equivFin (MulChar (ZMod q) ℂ)).symm
        ⟨j % Fintype.card (MulChar (ZMod q) ℂ), Nat.mod_lt _ Fintype.card_pos⟩ := by
    unfold chiChar at heq
    rw [dif_neg hqne, dif_neg hqne] at heq
    exact heq
  have h := Equiv.injective (Fintype.equivFin (MulChar (ZMod q) ℂ)).symm heq'
  have h2 : i % Fintype.card (MulChar (ZMod q) ℂ) = j % Fintype.card (MulChar (ZMod q) ℂ) :=
    congrArg Fin.val h
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  exact h2
/-- A non-principal character sums to 0 over the unit classes. -/
lemma sum_chiValue_units_eq_zero (q i : ℕ) (hq : 0 < q) (hi_mem : i ∈ charIndexSet q)
    (hi : i ≠ principalCharLabel q) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), chiValue q i a) = 0 := by
  haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  -- reduce to the full sum over ZMod q
  have h2 : (∑ a ∈ Finset.range q, chiValue q i a) = ∑ x : ZMod q, chiChar q i x := by
    calc (∑ a ∈ Finset.range q, chiValue q i a)
        = ∑ a ∈ Finset.range q, chiChar q i (a : ZMod q) := by
          apply Finset.sum_congr rfl
          intro a ha
          exact chiValue_eq_chiChar q i a hq
      _ = ∑ x : ZMod q, chiChar q i x := sum_range_zmod q (fun x => chiChar q i x)
  -- non-unit terms are 0
  have hle : ∀ a ∈ Finset.range q, chiValue q i a ≠ 0 → Nat.Coprime a q := by
    intro a ha hne
    by_contra hcop
    apply hne
    have hnu : ¬ IsUnit ((a : ZMod q)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact hcop
    rw [chiValue_eq_chiChar q i a hq]
    exact MulChar.map_nonunit (chiChar q i) hnu
  have h3 : (∑ a ∈ Finset.range q, chiValue q i a)
      = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), chiValue q i a := by
    rw [← Finset.sum_filter_of_ne (p := fun a => Nat.Coprime a q) hle]
  -- χ ≠ 1 ⟹ the full sum is 0
  have hne : chiChar q i ≠ (1 : MulChar (ZMod q) ℂ) := by
    intro h1
    apply hi
    have hp_mem : principalCharLabel q ∈ charIndexSet q := principalCharLabel_mem q hq
    have heq : chiChar q i = chiChar q (principalCharLabel q) := by
      rw [h1, chiChar_principal_eq_one q hq]
    exact chiChar_injective_on q hq i (principalCharLabel q) hi_mem hp_mem heq
  have hsum0 : (∑ x : ZMod q, chiChar q i x) = 0 := MulChar.sum_eq_zero_of_ne_one hne
  rw [h3] at h2
  rw [h2, hsum0]


lemma chiValue_periodic_mul (q i r k : ℕ) : chiValue q i (r + q * k) = chiValue q i r := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 : r + q * (k + 1) = (r + q * k) + q := by ring
      rw [h1, chiValue_periodic, ih]

/-- `(n % q).Coprime q ↔ n.Coprime q`. -/
lemma coprime_mod_left_iff (n q : ℕ) : Nat.Coprime (n % q) q ↔ Nat.Coprime n q := by
  have hgcd : (n % q).gcd q = n.gcd q := by
    rw [← Nat.gcd_rec q n, Nat.gcd_comm]
  rw [Nat.coprime_iff_gcd_eq_one, hgcd, ← Nat.coprime_iff_gcd_eq_one]

/-- `ψ_χ(N) = Σ_{a∈units} χ(a)·ψ(N;q,a)`. -/
lemma dirichletCharLSum_eq_sum_psiAP (N q i : ℕ) (hq : 0 < q) :
    dirichletCharLSum (chiValue q i) (N:ℝ)
      = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          chiValue q i a * (chebyshevPsiAP (N:ℝ) q a : ℂ) := by
  have hL : dirichletCharLSum (chiValue q i) (N:ℝ)
      = ∑ n ∈ Finset.range (N + 1), chiValue q i n * (vonMangoldt n : ℂ) := by
    unfold dirichletCharLSum
    rw [Nat.floor_natCast]
  -- first rewrite the RHS as a double sum
  have hR : (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          chiValue q i a * (chebyshevPsiAP (N:ℝ) q a : ℂ))
      = ∑ n ∈ Finset.range (N + 1),
          (vonMangoldt n : ℂ) *
            (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if n % q = a % q then chiValue q i a else 0)) := by
    have hstep1 : (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          chiValue q i a * (chebyshevPsiAP (N:ℝ) q a : ℂ))
        = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∑ n ∈ Finset.range (N + 1),
              (if n % q = a % q then chiValue q i a * (vonMangoldt n : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      unfold chebyshevPsiAP
      rw [Nat.floor_natCast, Finset.sum_filter]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases h : n % q = a % q <;> simp [h]
    rw [hstep1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases h : n % q = a % q
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; ring
  -- inner sum
  have hinner : ∀ n ∈ Finset.range (N + 1),
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        (if n % q = a % q then chiValue q i a else 0))
        = if Nat.Coprime n q then chiValue q i n else 0 := by
    intro n hn
    set r := n % q with hr
    have hrlt : r < q := Nat.mod_lt _ hq
    have hstep : (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        (if n % q = a % q then chiValue q i a else 0))
        = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            (if a = r then chiValue q i a else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      have hmod : a % q = a := Nat.mod_eq_of_lt ha.1
      by_cases h : a = r
      · have h2 : n % q = a % q := by rw [hmod, h, hr]
        rw [if_pos h2, if_pos h]
      · have h2 : ¬ (n % q = a % q) := by
          intro hh
          apply h
          have hh' : n % q = a := by rwa [hmod] at hh
          rw [hr]
          exact hh'.symm
        rw [if_neg h2, if_neg h]
    rw [hstep, Finset.sum_ite_eq']
    by_cases hc : Nat.Coprime n q
    · rw [if_pos hc]
      have hrmem : r ∈ (Finset.range q).filter (fun a => Nat.Coprime a q) := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hrlt, (coprime_mod_left_iff n q).mpr hc⟩
      rw [if_pos hrmem]
      have hn_eq : r + q * (n / q) = n := by
        rw [hr]
        exact Nat.mod_add_div n q
      rw [show n = r + q * (n / q) from hn_eq.symm]
      exact (chiValue_periodic_mul q i r (n / q)).symm
    · rw [if_neg hc]
      have hrnot : r ∉ (Finset.range q).filter (fun a => Nat.Coprime a q) := by
        rw [Finset.mem_filter, Finset.mem_range]
        intro h
        exact hc ((coprime_mod_left_iff n q).mp h.2)
      rw [if_neg hrnot]
  rw [hL, hR]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hinner n hn]
  by_cases hc : Nat.Coprime n q
  · rw [if_pos hc]; ring
  · rw [if_neg hc, chiValue_eq_zero_of_not_coprime q i n hq hc]; ring


lemma card_filter_coprime_range (q : ℕ) :
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
  have h1 := Nat.totient_eq_card_coprime q
  have hfilter : (Finset.range q).filter (fun a => Nat.Coprime a q)
      = (Finset.range q).filter (fun a => q.Coprime a) := by
    apply Finset.filter_congr
    intro a ha
    rw [Nat.coprime_comm]
  rw [hfilter]
  exact h1.symm

/-- `ψ_χ` corollary of Siegel–Walfisz: for any non-principal character mod `q` (including the Siegel exception),
when `q ≤ (log N)^2` we have `|ψ_χ(N)| ≤ C·φ(q)·N·exp(−c√log N)` (taking `A = 1`). -/
theorem psi_chi_SW_bound (q : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ i : ℕ, i ∈ charIndexSet q → i ≠ principalCharLabel q →
        ∀ N : ℕ, N₀ ≤ N → (q:ℝ) ≤ (Real.log (N:ℝ)) ^ (2:ℝ) →
          ‖dirichletCharLSum (chiValue q i) (N:ℝ)‖
            ≤ C * (Nat.totient q : ℝ) * (N:ℝ)
                * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hSW⟩ := siegel_walfisz 1 (by norm_num)
  refine ⟨c₁, hc₁, C₁, hC₁, 3, ?_⟩
  intro i hi hi0 N hN hqle
  have hN3 : 3 ≤ N := hN
  -- q ≥ 2 (otherwise there is no non-principal character)
  have hq2 : 2 ≤ q := by
    rcases Nat.lt_or_ge q 2 with h | h
    · interval_cases q
      · exfalso
        simpa [charIndexSet] using hi
      · exfalso
        have hip : i < Nat.totient 1 := by simpa [charIndexSet] using hi
        have hi0' : i = 0 := by
          have : i < 1 := by simpa using hip
          omega
        apply hi0
        rw [hi0']
        unfold principalCharLabel
        rw [dif_neg (by decide : ¬ (1:ℕ) = 0)]
        have hlt : ((Fintype.equivFin (MulChar (ZMod 1) ℂ)) 1).val < 1 := by
          have h1 := Fin.isLt ((Fintype.equivFin (MulChar (ZMod 1) ℂ)) 1)
          have hc : Fintype.card (MulChar (ZMod 1) ℂ) = 1 := by
            have h0 : Fintype.card (MulChar (ZMod 1) ℂ) = Nat.totient 1 := by
              rw [← Nat.card_eq_fintype_card]
              exact card_mulChar_eq_totient 1
            simpa using h0
          omega
        have hz : ((Fintype.equivFin (MulChar (ZMod 1) ℂ)) 1).val = 0 := by omega
        rw [hz]
    · exact h
  have hqpos : 0 < q := by omega
  have hφpos : (0:ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hqpos
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogNpos : 0 < Real.log (N:ℝ) := Real.log_pos hN1
  have hLnn : (0:ℝ) ≤ Real.log (N:ℝ) := le_of_lt hlogNpos
  -- expansion
  rw [dirichletCharLSum_eq_sum_psiAP N q i hqpos]
  set F : Finset ℕ := (Finset.range q).filter (fun a => Nat.Coprime a q) with hF
  -- term-by-term error bound
  have herr : ∀ a ∈ F, ‖(((chebyshevPsiAP (N:ℝ) q a : ℝ) : ℂ) - (((N:ℝ)/(Nat.totient q:ℝ) : ℝ) : ℂ))‖
      ≤ C₁ * (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) := by
    intro a ha
    rw [hF, Finset.mem_filter] at ha
    have hN2 : 2 ≤ N := by omega
    have hqle' : (q:ℝ) ≤ Real.log (N:ℝ) ^ (2 * (1:ℝ)) := by simpa using hqle
    have h := hSW q a ha.2 hq2 N hN2 hqle'
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h
  have hsumzero : (∑ a ∈ F, chiValue q i a) = 0 := by
    rw [hF]; exact sum_chiValue_units_eq_zero q i hqpos hi hi0
  have hdecomp : (∑ a ∈ F, chiValue q i a * (chebyshevPsiAP (N:ℝ) q a : ℂ))
      = (∑ a ∈ F, chiValue q i a * (((chebyshevPsiAP (N:ℝ) q a : ℝ) : ℂ) - (((N:ℝ)/(Nat.totient q:ℝ) : ℝ) : ℂ)))
        + (((N:ℝ)/(Nat.totient q:ℝ) : ℝ) : ℂ) * (∑ a ∈ F, chiValue q i a) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hdecomp, hsumzero, mul_zero, add_zero]
  have hbound : ‖∑ a ∈ F, chiValue q i a * (((chebyshevPsiAP (N:ℝ) q a : ℝ) : ℂ) - (((N:ℝ)/(Nat.totient q:ℝ) : ℝ) : ℂ))‖
      ≤ (F.card : ℝ) * (C₁ * (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ)))) := by
    have hsumle : (∑ a ∈ F, ‖chiValue q i a * (((chebyshevPsiAP (N:ℝ) q a : ℝ) : ℂ) - (((N:ℝ)/(Nat.totient q:ℝ) : ℝ) : ℂ))‖)
        ≤ ∑ a ∈ F, (C₁ * (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ)))) := by
      apply Finset.sum_le_sum
      intro a ha
      have hχ : ‖chiValue q i a‖ ≤ 1 := chiValue_norm_le_one q i a
      calc ‖chiValue q i a * (((chebyshevPsiAP (N:ℝ) q a : ℝ) : ℂ) - (((N:ℝ)/(Nat.totient q:ℝ) : ℝ) : ℂ))‖
          = ‖chiValue q i a‖ * ‖(((chebyshevPsiAP (N:ℝ) q a : ℝ) : ℂ) - (((N:ℝ)/(Nat.totient q:ℝ) : ℝ) : ℂ))‖ := norm_mul _ _
        _ ≤ 1 * (C₁ * (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ)))) :=
            mul_le_mul hχ (herr a ha) (norm_nonneg _) (by positivity)
        _ = C₁ * (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) := one_mul _
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans hsumle ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (F.card : ℝ) = (Nat.totient q : ℝ) := by
    rw [hF]; exact_mod_cast card_filter_coprime_range q
  rw [hcard] at hbound
  calc _ ≤ (Nat.totient q : ℝ) * (C₁ * (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ)))) := hbound
    _ = C₁ * (Nat.totient q : ℝ) * (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) := by ring


open Goldbach.CharAbel
/-- Auxiliary monotonicity: `h(u) = u − c√u` is increasing on `[c²/4, ∞)`. -/
lemma hmono_sqrt {c : ℝ} (hc : 0 < c) :
    ∀ u v : ℝ, c^2/4 ≤ u → u ≤ v → u - c * Real.sqrt u ≤ v - c * Real.sqrt v := by
  intro u v hu huv
  have hu0 : 0 ≤ u := by nlinarith [sq_nonneg c]
  have hv0 : 0 ≤ v := le_trans hu0 huv
  have hsum : c ≤ Real.sqrt v + Real.sqrt u := by
    have h1 : c/2 ≤ Real.sqrt u := by
      rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ c/2)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h2 : Real.sqrt u ≤ Real.sqrt v := Real.sqrt_le_sqrt huv
    linarith
  have hpos : 0 < Real.sqrt v + Real.sqrt u := by
    have := Real.sqrt_nonneg u
    have := Real.sqrt_nonneg v
    have hcpos : 0 < c := hc
    linarith
  have hdiff : Real.sqrt v - Real.sqrt u = (v - u) / (Real.sqrt v + Real.sqrt u) := by
    rw [eq_div_iff (ne_of_gt hpos)]
    nlinarith [Real.sq_sqrt hv0, Real.sq_sqrt hu0]
  have hmain : c * (Real.sqrt v - Real.sqrt u) ≤ v - u := by
    rw [hdiff, mul_div_assoc']
    rw [div_le_iff₀ hpos]
    nlinarith [hsum, sub_nonneg.mpr huv]
  linarith

/-- Monotonicity of the product decay: `t·exp(−c√log t)` is increasing for `t ≥ exp(c²/4)`. -/
lemma rpow_decay_mono {c : ℝ} (hc : 0 < c) {x y : ℝ}
    (hx : Real.exp (c^2/4) ≤ x) (hxy : x ≤ y) :
    x * Real.exp (-c * Real.sqrt (Real.log x)) ≤ y * Real.exp (-c * Real.sqrt (Real.log y)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos (c^2/4)) (le_trans hx hxy)
  have hlogx : c^2/4 ≤ Real.log x := by
    rw [← Real.log_exp (c^2/4)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hlogxy : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have h := hmono_sqrt hc (Real.log x) (Real.log y) hlogx hlogxy
  have hxsplit : x * Real.exp (-c * Real.sqrt (Real.log x))
      = Real.exp (Real.log x - c * Real.sqrt (Real.log x)) := by
    rw [Real.exp_sub, Real.exp_log hx0]
    rw [show -c * Real.sqrt (Real.log x) = -(c * Real.sqrt (Real.log x)) from by ring, Real.exp_neg]
    field_simp
  have hysplit : y * Real.exp (-c * Real.sqrt (Real.log y))
      = Real.exp (Real.log y - c * Real.sqrt (Real.log y)) := by
    rw [Real.exp_sub, Real.exp_log hy0]
    rw [show -c * Real.sqrt (Real.log y) = -(c * Real.sqrt (Real.log y)) from by ring, Real.exp_neg]
    field_simp
  rw [hxsplit, hysplit]
  exact Real.exp_le_exp.mpr h

/-- Clean SW (exceptional-branch) bound for `T_χ`. -/
theorem Tchi_SW_clean (q : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ i : ℕ, i ∈ charIndexSet q → i ≠ principalCharLabel q →
        ∀ N : ℕ, N₀ ≤ N → (q:ℝ) ≤ (Real.log (N:ℝ)) ^ (2:ℝ) →
          ∀ β : ℝ, 2 * Real.pi * |β| ≤ 1 →
            ‖Tchi N q i β‖
              ≤ C * (((N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) + 1)
                  * (1 + 4 * Real.pi * (N:ℝ) * |β|))
                + 2 * ((q:ℝ) + 1) * Real.log (N:ℝ) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, N₀₁, hSW⟩ := psi_chi_SW_bound q
  obtain ⟨C₂, hC₂, hψle⟩ := chebyshevPsi_le_const_mul
  set X : ℝ := max (Real.exp (Real.sqrt (q:ℝ)))
      (max (Real.exp (c₁^2/4)) ((N₀₁:ℝ) + 2)) with hX
  have hXexp1 : Real.exp (Real.sqrt (q:ℝ)) ≤ X := le_max_left _ _
  have hXexp2 : Real.exp (c₁^2/4) ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hXN₀ : (N₀₁:ℝ) + 2 ≤ X := le_trans (le_max_right _ _) (le_max_right _ _)
  set K₀ : ℕ := max (Nat.ceil X) 3 with hK
  have hK3 : 3 ≤ K₀ := le_max_right _ _
  have hKceil : Nat.ceil X ≤ K₀ := le_max_left _ _
  refine ⟨c₁, hc₁, max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ)) + 1, by positivity,
    max (K₀ + 1) (N₀₁ + 1), ?_⟩
  intro i hi hi0 N hN hqle β hβ
  have hNbig : K₀ ≤ N := by
    have h1 : K₀ + 1 ≤ max (K₀ + 1) (N₀₁ + 1) := le_max_left _ _
    omega
  have hNpos : (0:ℝ) < (N:ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hN3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
  have hlogNpos : 0 < Real.log (N:ℝ) := by
    have h1 : (1:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
    exact Real.log_pos h1
  have hLnn : (0:ℝ) ≤ Real.log (N:ℝ) := le_of_lt hlogNpos
  have hfac : (0:ℝ) ≤ 1 + 4 * Real.pi * (N:ℝ) * |β| := by positivity
  -- partial-sum bound
  set D : ℝ := C₁ * (Nat.totient q : ℝ) * ((N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ)))) with hD
  set M : ℝ := max (C₂ * (K₀:ℝ)) D with hM
  have hDnn : 0 ≤ D := by rw [hD]; positivity
  have hMnn : 0 ≤ M := by rw [hM]; positivity
  have hpartial : ∀ n : ℕ, n ≤ N →
      ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖ ≤ M := by
    intro n hn
    by_cases hnK : n < K₀
    · have h1 : ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖
          ≤ chebyshevPsi (n:ℝ) := chi_vonMangoldt_sum_le_psi q i n
      have h2 : chebyshevPsi (n:ℝ) ≤ C₂ * (n:ℝ) := by
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · subst h0
          simp [chebyshevPsi, vonMangoldt_zero]
        · have hnn : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hpos
          exact hψle (n:ℝ) hnn
      have h3 : (n:ℝ) ≤ (K₀:ℝ) := by exact_mod_cast (by omega : n ≤ K₀)
      have h4 : C₂ * (n:ℝ) ≤ C₂ * (K₀:ℝ) := mul_le_mul_of_nonneg_left h3 (le_of_lt hC₂)
      have h5 : C₂ * (K₀:ℝ) ≤ M := by rw [hM]; exact le_max_left _ _
      linarith
    · push_neg at hnK
      have hceiln : (Nat.ceil X : ℝ) ≤ (n:ℝ) := by
        have h2 : Nat.ceil X ≤ n := by omega
        exact_mod_cast h2
      have hnX : X ≤ (n:ℝ) := le_trans (Nat.le_ceil X) hceiln
      have hnn₀ : N₀₁ ≤ n := by
        have h3 : (N₀₁:ℝ) + 2 ≤ (n:ℝ) := le_trans hXN₀ hnX
        have h4 : N₀₁ + 2 ≤ n := by exact_mod_cast h3
        omega
      have hsqrtq : Real.sqrt (q:ℝ) ≤ Real.log (n:ℝ) := by
        have h1 : Real.exp (Real.sqrt (q:ℝ)) ≤ (n:ℝ) := le_trans hXexp1 hnX
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rwa [Real.log_exp] at h2
      have hnpos : (0:ℝ) < (n:ℝ) := by
        have h1 : Real.exp (Real.sqrt (q:ℝ)) ≤ (n:ℝ) := le_trans hXexp1 hnX
        exact lt_of_lt_of_le (Real.exp_pos _) h1
      have hqle_n : (q:ℝ) ≤ (Real.log (n:ℝ)) ^ (2:ℝ) := by
        have hqnn : (0:ℝ) ≤ (q:ℝ) := by positivity
        have hsq : (Real.sqrt (q:ℝ)) ^ (2:ℝ) = (q:ℝ) := by
          rw [show (2:ℝ) = ((2:ℕ):ℝ) from by norm_num, Real.rpow_natCast]
          exact Real.sq_sqrt hqnn
        rw [← hsq]
        exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrtq (by norm_num)
      have hSW' := hSW i hi hi0 n hnn₀ hqle_n
      have hnle : (n:ℝ) ≤ (N:ℝ) := by exact_mod_cast hn
      have hmono : (n:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (n:ℝ)))
          ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) := by
        have hx : Real.exp (c₁^2/4) ≤ (n:ℝ) := le_trans hXexp2 hnX
        exact rpow_decay_mono hc₁ hx hnle
      have h2 : ‖dirichletCharLSum (chiValue q i) (n:ℝ)‖ ≤ D := by
        rw [hD]
        calc ‖dirichletCharLSum (chiValue q i) (n:ℝ)‖
            ≤ C₁ * (Nat.totient q : ℝ) * (n:ℝ)
                * Real.exp (-c₁ * Real.sqrt (Real.log (n:ℝ))) := hSW'
          _ = C₁ * (Nat.totient q : ℝ) * ((n:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (n:ℝ)))) := by ring
          _ ≤ C₁ * (Nat.totient q : ℝ) * ((N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ)))) := by
              apply mul_le_mul_of_nonneg_left hmono (by positivity)
      have h3 : ‖dirichletCharLSum (chiValue q i) (n:ℝ)‖
          = ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖ := by
        rw [dirichletCharLSum_natCast_eq]
      have h4 : D ≤ M := by rw [hM]; exact le_max_right _ _
      rw [h3] at h2
      linarith
  -- Abel
  have hfull : ‖∑ n ∈ Finset.range (N + 1),
      chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖
      ≤ M * (1 + 4 * Real.pi * (N:ℝ) * |β|) := by
    have hfun : (fun n => chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ)))
        = fun n => (chiValue q i n * (vonMangoldt n : ℂ)) * e (β * (n : ℝ)) := by
      funext n; ring
    rw [hfun]
    exact twisted_sum_bound N (fun n => chiValue q i n * (vonMangoldt n : ℂ)) β M
      hpartial hMnn hβ
  have hnc := noncoprime_chi_part_le' N q i (by
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · subst hq0; simp [charIndexSet] at hi
    · exact hqpos) β
  rw [Tchi_eq_twisted_sum_sub]
  have htri := norm_sub_le (∑ n ∈ Finset.range (N + 1),
        chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ)))
    (∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q),
          chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ)))
  -- M(1+fac) ≤ max(...)·((NE+1)(1+fac))
  have hNEpos : (0:ℝ) ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) := by positivity
  have hNE : (0:ℝ) ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) + 1 := by linarith
  have hNE1 : (1:ℝ) ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) + 1 := by linarith
  have hc₀ : (0:ℝ) < max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ)) + 1 := by positivity
  have hMle : M ≤ (max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ))) *
      ((N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) + 1) := by
    rw [hM]
    apply max_le
    · have h0 : (0:ℝ) ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) + 1 := hNE
      have hle : C₂ * (K₀:ℝ) ≤ max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ)) := le_max_right _ _
      calc C₂ * (K₀:ℝ) ≤ max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ)) := hle
        _ = max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ)) * 1 := by ring
        _ ≤ max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ))
              * ((N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) + 1) := by
            exact mul_le_mul_of_nonneg_left hNE1 (by positivity)
    · rw [hD]
      have hle : C₁ * (Nat.totient q : ℝ) ≤ max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ)) := le_max_left _ _
      have hE : (0:ℝ) ≤ Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) := (Real.exp_pos _).le
      calc C₁ * (Nat.totient q : ℝ) * ((N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))))
          ≤ max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ))
              * ((N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ)))) := by
            apply mul_le_mul_of_nonneg_right hle (by positivity)
        _ ≤ max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ))
              * ((N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) + 1) := by
            exact mul_le_mul_of_nonneg_left (by linarith [hNEpos] : (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) + 1) (by positivity)
  have hfinal : M * (1 + 4 * Real.pi * (N:ℝ) * |β|)
      ≤ (max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ)) + 1)
          * (((N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) + 1)
              * (1 + 4 * Real.pi * (N:ℝ) * |β|)) := by
    have h1 : M * (1 + 4 * Real.pi * (N:ℝ) * |β|)
        ≤ (max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ)))
            * ((N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) + 1)
            * (1 + 4 * Real.pi * (N:ℝ) * |β|) := by
      calc M * (1 + 4 * Real.pi * (N:ℝ) * |β|)
          ≤ (max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ))
              * ((N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) + 1)) * (1 + 4 * Real.pi * (N:ℝ) * |β|) :=
            mul_le_mul_of_nonneg_right hMle hfac
        _ = _ := rfl
    have h2 : (max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ)))
          * ((N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) + 1)
          * (1 + 4 * Real.pi * (N:ℝ) * |β|)
        ≤ (max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ)) + 1)
          * (((N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) + 1)
              * (1 + 4 * Real.pi * (N:ℝ) * |β|)) := by
      have h0 : (0:ℝ) ≤ ((N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) + 1)
          * (1 + 4 * Real.pi * (N:ℝ) * |β|) := by positivity
      have h3 : max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ))
          ≤ max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ)) + 1 := by linarith
      calc (max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ)))
            * ((N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) + 1)
            * (1 + 4 * Real.pi * (N:ℝ) * |β|)
          = (max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ)))
            * (((N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) + 1)
                * (1 + 4 * Real.pi * (N:ℝ) * |β|)) := by ring
        _ ≤ (max (C₁ * (Nat.totient q : ℝ)) (C₂ * (K₀:ℝ)) + 1)
            * (((N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) + 1)
                * (1 + 4 * Real.pi * (N:ℝ) * |β|)) := by
            apply mul_le_mul_of_nonneg_right h3 h0
    linarith [h1, h2]
  have hnc2 : ((q:ℝ) + 1) * Real.log (N:ℝ) ≤ 2 * ((q:ℝ) + 1) * Real.log (N:ℝ) := by
    have h1 : (0:ℝ) ≤ ((q:ℝ) + 1) * Real.log (N:ℝ) := by positivity
    linarith
  linarith [hfull, hnc, htri, hfinal, hnc2]

end Goldbach.CharBound
