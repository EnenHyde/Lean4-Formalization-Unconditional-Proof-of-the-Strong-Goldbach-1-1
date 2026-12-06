import Goldbach.Definitions
import Goldbach.Chapter5_WeightedSubstitution
import Goldbach.Chapter6_MainTermIdentity
import Goldbach.Chapter20b_TypeITargets
import Goldbach.Chapter21_Synthesis
import Goldbach.Chapter22_FinalAssembly
import Goldbach.PerronCoefficientLeft
import Goldbach.PerronProductSecondClass
import Goldbach.PerronCenteredR1
import Goldbach.PerronRepresentation

/-!
# The main theorem: the strong Goldbach conjecture

Every even integer `N ≥ N₀` is a sum of two primes (the paper's Theorem 21.3).

**Scope note.** This is the paper's "sufficiently large" form, *not* the classical statement
"every even `N > 2`".  The transition from one to the other needs (i) an **explicit/effective**
threshold `N₀` and (ii) a finite verification of all even `N < N₀`.  In the paper, the threshold of
Theorem 21.3 is **ineffective** (Siegel–Walfisz), while the explicit constant-fraction threshold of
Theorem 21.7 / Appendix J is `N₀' = e^{10^36}`, far beyond the range `≈ 4·10^18` covered by numerical
verification.  Hence the classical all-`N` statement is **not** claimed here; see
`AUDIT_ASSUMPTIONS.md` and `strong_goldbach_of_finite_check` below.
Here it is derived from `Chapter22_FinalAssembly.strong_goldbach_main_assembly` (the final
assembly of Theorem 21.3; the statement is not duplicated in `Chapter21_Synthesis` because the
assembly needs the Chapter 20b targets, which are imported after Chapter 21).
-/

/-- The strong Goldbach conjecture (Theorem 21.3).
Final assembly of the paper's Theorem 21.3, chained here to
`Chapter22_FinalAssembly.strong_goldbach_main_assembly`. -/
theorem strong_goldbach_conjecture :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_main_assembly

/-- Combining the "sufficiently large" theorem with a finite verification below the threshold gives
the classical form of the conjecture (all even `N > 2`).  The package proves the former; the finite
verification below the threshold is **not** available, so the all-`N` form is not claimed here.
See `AUDIT_ASSUMPTIONS.md`. -/
theorem strong_goldbach_of_finite_check (M : ℕ)
    (hlarge : ∀ N : ℕ, M ≤ N → Even N → 0 < goldbachReps N)
    (hsmall : ∀ N : ℕ, Even N → 2 < N → N < M → 0 < goldbachReps N) :
    ∀ N : ℕ, Even N → 2 < N → 0 < goldbachReps N := by
  intro N hEven hN2
  by_cases hNM : M ≤ N
  · exact hlarge N hNM hEven
  · exact hsmall N hEven hN2 (by omega)
