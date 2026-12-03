import Goldbach.Definitions
import Goldbach.Chapter5_WeightedSubstitution
import Goldbach.Chapter6_MainTermIdentity
import Goldbach.Chapter20b_TypeITargets
import Goldbach.Chapter21_Synthesis
import Goldbach.Chapter22_FinalAssembly

/-!
# The main theorem: the strong Goldbach conjecture

Every even integer `N ≥ N₀` is a sum of two primes (Theorem 21.3).
Here it is derived from `Chapter21_Synthesis.strong_goldbach_main`.
-/

/-- The strong Goldbach conjecture (Theorem 21.3).
Final assembly of the paper's Theorem 21.3, chained here to `Chapter21_Synthesis.strong_goldbach_main`. -/
theorem strong_goldbach_conjecture :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_main_assembly
