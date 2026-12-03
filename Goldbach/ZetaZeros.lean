/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Zeros of the Riemann zeta function: trivial zeros vs. the critical strip

The paper (Chapters 18/19) uses the classical fact that every nontrivial zero of `ζ` lies in the
open critical strip `0 < Re ρ < 1`; in the formalization this was carried as the opaque axiom
`zeta_zeros_critical_strip`, because `zetaZeros` is opaque data.

This file **proves the classification** directly from the Riemann zeta function, using mathlib's
functional equation, the non-vanishing on `Re ≥ 1`, and the trivial zeros at `-2, -4, ...`:

* `riemannZeta_eq_zero_trivial_or_strip` : if `ζ s = 0`, then either `s` is a trivial zero
  (`s = -2(n+1)`) or `0 < s.re ∧ s.re < 1`;
* as a corollary, any zero which is *not* trivial lies in the open critical strip.

These results are the mathematical input needed to replace the opaque `zetaZeros` data by a
concrete finite truncation of the zeros of `ζ`.
-/

import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

open Complex

noncomputable section

namespace Goldbach

private lemma two_pi_ne_zero : ((2 * (Real.pi : ℂ))) ≠ 0 := by
  refine mul_ne_zero two_ne_zero ?_
  exact ofReal_ne_zero.mpr Real.pi_ne_zero

private lemma pi_ne_zero_c : ((Real.pi : ℂ)) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero

/-- From `π z / 2 = (2k+1) π / 2` (with `π ≠ 0`) conclude `z = 2k+1`. -/
private lemma eq_int_of_pi_mul_div_two {z : ℂ} {k : ℤ}
    (h : (Real.pi : ℂ) * z / 2 = ((2 * k + 1 : ℤ) : ℂ) * (Real.pi : ℂ) / 2) :
    z = ((2 * k + 1 : ℤ) : ℂ) := by
  have h2 : (Real.pi : ℂ) * z = ((2 * k + 1 : ℤ) : ℂ) * (Real.pi : ℂ) := by
    have := congrArg (fun w : ℂ => 2 * w) h
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h3 := congrArg (fun w : ℂ => w * ((Real.pi : ℂ))⁻¹) h2
  simpa [mul_assoc, mul_comm, mul_left_comm, inv_mul_cancel₀ pi_ne_zero_c] using h3

/-- The `cos` factor in the functional equation vanishes. -/
private lemma cos_factor_eq_zero_of_prod_zero {A G C Z : ℂ}
    (hprod : ((2 : ℂ) * A * G) * C * Z = 0)
    (hA : A ≠ 0) (hG : G ≠ 0) (hZ : Z ≠ 0) : C = 0 := by
  have h2A : (2 : ℂ) * A ≠ 0 := mul_ne_zero two_ne_zero hA
  have h2AG : ((2 : ℂ) * A) * G ≠ 0 := mul_ne_zero h2A hG
  have hX : (((2 : ℂ) * A) * G) * Z ≠ 0 := mul_ne_zero h2AG hZ
  rcases mul_eq_zero.mp hprod with h | hZ'
  · rcases mul_eq_zero.mp h with h | hC
    · rcases mul_eq_zero.mp h with h | hG'
      · exfalso
        rcases mul_eq_zero.mp h with h | hA'
        · exact absurd h (by norm_num)
        · exact hA hA'
      · exfalso; exact hG hG'
    · exact hC
  · exfalso; exact hZ hZ'

/-- If `Re s ≤ 0` and `s` is not a trivial zero of `ζ`, then `ζ s ≠ 0`.

Proof: for `s = -n` with `n` odd, the functional equation expresses `ζ(-n)` as a product whose
factors are all non-zero; for `s` not of the form `-n`, the functional equation with argument
`1 - s` shows that `cos (π(1-s)/2) = 0`, hence `s = -2k` with `k ≥ 0`, i.e. `s = 0` or a trivial
zero — both excluded. -/
theorem riemannZeta_ne_zero_of_re_nonpos_of_not_trivial {s : ℂ} (hs : s.re ≤ 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : riemannZeta s ≠ 0 := by
  intro hz
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [riemannZeta_zero] at hz
    norm_num at hz
  by_cases hN : ∃ n : ℕ, s = -n
  · -- `s = -n`, `n > 0`
    obtain ⟨n, rfl⟩ := hN
    have hnpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        exfalso
        exact hs0 (by norm_num)
      · exact hn
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- `n` even, `s = -2m, m ≥ 1` is trivial
      have hmpos : 0 < m := by omega
      apply hnt
      refine ⟨m - 1, ?_⟩
      have hcast : ((n : ℂ)) = (2 * (m : ℂ)) := by
        rw [hm]; push_cast; ring
      rw [hcast]
      have hm1 : (m : ℂ) = ((m - 1 : ℕ) : ℂ) + 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
      rw [hm1]; ring
    · -- `n` odd: functional equation at `n + 1`
      have hodd : Odd n := ⟨m, by omega⟩
      have hne : ∀ l : ℕ, ((n : ℂ) + 1) ≠ -l := by
        intro l hl
        have hre : (n : ℝ) + 1 = -(l : ℝ) := by
          simpa using congrArg Complex.re hl
        have hl0 : (0:ℝ) ≤ (l : ℝ) := by positivity
        have hn0 : (0:ℝ) ≤ (n : ℝ) := by positivity
        linarith
      have hne1 : ((n : ℂ) + 1) ≠ 1 := by
        intro h
        have hn0 : n = 0 := by
          have h1 : (n : ℝ) + 1 = 1 := by
            simpa using congrArg Complex.re h
          have : (n : ℝ) = 0 := by linarith
          exact_mod_cast this
        omega
      have hfac := riemannZeta_one_sub (s := ((n : ℂ) + 1)) hne hne1
      have hz' : riemannZeta (1 - ((n : ℂ) + 1)) = 0 := by
        have hsub : 1 - ((n : ℂ) + 1) = -(n : ℂ) := by ring
        rw [hsub]; simpa using hz
      rw [hz'] at hfac
      have hA : ((2 * (Real.pi : ℂ)) ^ (-((n : ℂ) + 1))) ≠ 0 := by
        refine Complex.cpow_ne_zero_iff.mpr (Or.inl ?_)
        exact two_pi_ne_zero
      have hG : Complex.Gamma ((n : ℂ) + 1) ≠ 0 := by
        refine Complex.Gamma_ne_zero_of_re_pos ?_
        have : (((n : ℂ) + 1)).re = (n : ℝ) + 1 := by simp
        rw [this]
        positivity
      have hζ : riemannZeta ((n : ℂ) + 1) ≠ 0 := by
        refine riemannZeta_ne_zero_of_one_lt_re ?_
        have : (((n : ℂ) + 1)).re = (n : ℝ) + 1 := by simp
        rw [this]
        have : (0:ℝ) < (n : ℝ) := by exact_mod_cast hnpos
        linarith
      have hprod : ((2 : ℂ) * ((2 * (Real.pi : ℂ)) ^ (-((n : ℂ) + 1)))
            * Complex.Gamma ((n : ℂ) + 1)) * Complex.cos (Real.pi * ((n : ℂ) + 1) / 2)
            * riemannZeta ((n : ℂ) + 1) = 0 := by
        exact hfac.symm
      have hcos0 : Complex.cos (Real.pi * ((n : ℂ) + 1) / 2) = 0 :=
        cos_factor_eq_zero_of_prod_zero hprod hA hG hζ
      rcases Complex.cos_eq_zero_iff.mp hcos0 with ⟨k, hk⟩
      have harg : ((n : ℂ) + 1) = ((2 * k + 1 : ℤ) : ℂ) :=
        eq_int_of_pi_mul_div_two (by simpa [mul_comm, mul_left_comm, mul_assoc] using hk)
      have hkey : (n : ℤ) + 1 = 2 * k + 1 := by
        have hℝ : (n : ℝ) + 1 = 2 * (k : ℝ) + 1 := by
          have := congrArg Complex.re harg
          push_cast at this
          simpa using this
        have : ((n : ℤ) + 1 : ℝ) = (2 * k + 1 : ℝ) := by push_cast; exact hℝ
        exact_mod_cast this
      rcases hodd with ⟨m', hm'⟩
      have hncast : (n : ℤ) = 2 * (m' : ℤ) + 1 := by
        rw [hm']; push_cast; ring
      omega
  · -- `s` is not of the form `-n`: functional equation with argument `1 - s`
    have hne : ∀ l : ℕ, (1 - s) ≠ -l := by
      intro l hl
      have hre : s.re = 1 + (l : ℝ) := by
        have := congrArg Complex.re hl
        have h1 : (((1 : ℂ) - s)).re = 1 - s.re := by simp
        have h2 : ((-(l : ℂ))).re = -(l : ℝ) := by simp
        rw [h1, h2] at this
        linarith
      linarith [show (0:ℝ) ≤ (l:ℝ) by positivity]
    have hne1 : (1 : ℂ) - s ≠ 1 := by
      intro h
      apply hs0
      linear_combination -h
    have hfac := riemannZeta_one_sub (s := (1 - s)) hne hne1
    have hz' : riemannZeta (1 - (1 - s)) = 0 := by
      rw [show 1 - (1 - s) = s from by ring]; exact hz
    rw [hz'] at hfac
    have hA : ((2 * (Real.pi : ℂ)) ^ (-(1 - s))) ≠ 0 := by
      refine Complex.cpow_ne_zero_iff.mpr (Or.inl ?_)
      exact two_pi_ne_zero
    have hG : Complex.Gamma (1 - s) ≠ 0 := by
      refine Complex.Gamma_ne_zero_of_re_pos ?_
      have : (1 - s).re = 1 - s.re := by simp
      rw [this]; linarith
    have hζ : riemannZeta (1 - s) ≠ 0 := by
      refine riemannZeta_ne_zero_of_one_le_re ?_
      have : (1 - s).re = 1 - s.re := by simp
      rw [this]; linarith
    have hprod : ((2 : ℂ) * ((2 * (Real.pi : ℂ)) ^ (-(1 - s))) * Complex.Gamma (1 - s))
          * Complex.cos (Real.pi * (1 - s) / 2) * riemannZeta (1 - s) = 0 := by
      exact hfac.symm
    have hcos0 : Complex.cos (Real.pi * (1 - s) / 2) = 0 :=
      cos_factor_eq_zero_of_prod_zero hprod hA hG hζ
    rcases Complex.cos_eq_zero_iff.mp hcos0 with ⟨k, hk⟩
    have harg : (1 : ℂ) - s = ((2 * k + 1 : ℤ) : ℂ) :=
      eq_int_of_pi_mul_div_two (by simpa [mul_comm, mul_left_comm, mul_assoc] using hk)
    have harg' : (1 : ℂ) - s = 2 * (k : ℂ) + 1 := by
      simpa using harg
    have hs_eq : s = -(2 * (k : ℂ)) := by linear_combination -harg'
    have hre : s.re = -(2 * (k : ℝ)) := by
      rw [hs_eq]; simp
    have hk_nonneg : 0 ≤ k := by
      have h2 : (0:ℝ) ≤ (k : ℝ) := by
        linarith [hs, hre]
      exact_mod_cast h2
    rcases eq_or_lt_of_le hk_nonneg with hk0 | hkpos
    · -- `k = 0` gives `s = 0`
      apply hs0
      rw [hs_eq, hk0.symm]
      push_cast
      ring
    · -- `k > 0`: `s = -2(m+1)` is a trivial zero
      obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := by
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ k - 1 by omega)
        exact ⟨m, by omega⟩
      apply hnt
      refine ⟨m, ?_⟩
      rw [hs_eq, hm]
      push_cast
      ring

/-- **Classification of the zeros of the Riemann zeta function**: every zero is either a trivial
zero (`-2, -4, -6, ...`) or lies in the open critical strip `0 < Re s < 1`. -/
theorem riemannZeta_eq_zero_trivial_or_strip {s : ℂ} (hs : riemannZeta s = 0) :
    (∃ n : ℕ, s = -2 * (n + 1)) ∨ (0 < s.re ∧ s.re < 1) := by
  by_cases htr : ∃ n : ℕ, s = -2 * (n + 1)
  · exact Or.inl htr
  · right
    constructor
    · by_contra h0
      push_neg at h0
      exact (riemannZeta_ne_zero_of_re_nonpos_of_not_trivial h0 htr) hs
    · by_contra h1
      push_neg at h1
      exact (riemannZeta_ne_zero_of_one_le_re h1) hs

/-- Any zero of `ζ` which is **not** trivial lies in the open critical strip. -/
theorem riemannZeta_nontrivial_zero_in_strip {s : ℂ} (hs : riemannZeta s = 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re ∧ s.re < 1 := by
  rcases riemannZeta_eq_zero_trivial_or_strip hs with h | h
  · exact absurd h hnt
  · exact h

/-- Finset version: a finite set of zeros of `ζ` containing no trivial zeros lies in the strip. -/
theorem finset_riemannZeta_zeros_in_strip (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, riemannZeta ρ = 0)
    (hnt : ∀ ρ ∈ S, ¬ ∃ n : ℕ, ρ = -2 * (n + 1)) :
    ∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 := by
  intro ρ hρ
  exact riemannZeta_nontrivial_zero_in_strip (hS ρ hρ) (hnt ρ hρ)

/-! ## A concrete finite truncation of the nontrivial zeros of `ζ`

The paper uses the nontrivial zeros with `|Im ρ| ≤ T(N)` (`T(N) = N^{1+ε}`).  We provide the
concrete finite set of zeros of `ζ` in the box `-1 ≤ Re ≤ 2`, `-T ≤ Im ≤ T` (the box excludes all
trivial zeros, which have `Re = -2,-4,... ≤ -2`). -/

/-- The truncated box `-1 ≤ Re s ≤ 2`, `-T ≤ Im s ≤ T` is compact. -/
private lemma isCompact_zetaBox (T : ℝ) :
    IsCompact {s : ℂ | s.re ∈ Set.Icc (-1 : ℝ) 2 ∧ s.im ∈ Set.Icc (-T) T} := by
  have h := (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 2)).reProdIm
    (isCompact_Icc : IsCompact (Set.Icc (-T) T))
  convert h using 1
  ext s
  simp [Complex.reProdIm]

/-- The actual finite set of zeros of `ζ` in the truncated critical box. -/
noncomputable def zetaZerosUpTo (T : ℝ) : Finset ℂ :=
  ((isCompact_zetaBox T).inter_riemannZetaZeros_finite).toFinset

/-- Membership in `zetaZerosUpTo`. -/
theorem mem_zetaZerosUpTo {T : ℝ} {ρ : ℂ} :
    ρ ∈ zetaZerosUpTo T ↔
      riemannZeta ρ = 0 ∧ ρ.re ∈ Set.Icc (-1 : ℝ) 2 ∧ ρ.im ∈ Set.Icc (-T) T := by
  unfold zetaZerosUpTo
  rw [Set.Finite.mem_toFinset]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, riemannZetaZeros,
    Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, hζ⟩
    exact ⟨hζ, h1, h2⟩
  · rintro ⟨hζ, h1, h2⟩
    exact ⟨⟨h1, h2⟩, hζ⟩

/-- Every element of the truncated zero set lies in the open critical strip. -/
theorem zetaZerosUpTo_subset_strip (T : ℝ) :
    ∀ ρ ∈ zetaZerosUpTo T, 0 < ρ.re ∧ ρ.re < 1 := by
  refine finset_riemannZeta_zeros_in_strip (zetaZerosUpTo T) ?_ ?_
  · intro ρ hρ
    exact (mem_zetaZerosUpTo.mp hρ).1
  · intro ρ hρ htriv
    obtain ⟨-, hre1, -⟩ := mem_zetaZerosUpTo.mp hρ
    obtain ⟨n, rfl⟩ := htriv
    have hre : ((-2 * ((n : ℂ) + 1))).re = -2 * ((n : ℝ) + 1) := by simp
    simp only [Set.mem_Icc] at hre1
    rw [hre] at hre1
    have : (0:ℝ) ≤ (n : ℝ) := by positivity
    linarith [hre1.1]

end Goldbach

