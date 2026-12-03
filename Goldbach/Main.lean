import Goldbach.Definitions
import Goldbach.Chapter5_WeightedSubstitution
import Goldbach.Chapter6_MainTermIdentity
import Goldbach.Chapter20b_TypeITargets
import Goldbach.Chapter21_Synthesis
import Goldbach.Chapter22_FinalAssembly

/-!
# The main theorem: the strong Goldbach conjecture

Every even integer `N ≥ N₀` is a sum of two primes (Theorem 21.3).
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
