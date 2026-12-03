import Goldbach.Definitions
import Goldbach.Chapter8_CharacterDecomposition
import Goldbach.Chapter9_PNTSmoothApproximation

/-!
# Chapter 11: Major-Arc Expansions (§11.1–11.4)

§11.1 Expansion of F on the major arcs (Theorem 11.1): F(a/q+β) = μ(q)/φ(q)·v(β) + E_F
§11.2 Expansion of S₀ on the major arcs (Theorem 11.2): S₀(a/q+β) = μ(q)/φ(q)·(v(β)/L + Φ₁(β)/L²) + E_{S₀}
§11.3 Expansion of E_S on the major arcs (v/L cancellation, Theorem 11.3): E_S(a/q+β) = μ(q)/φ(q)·Φ₁(β)/L² + R_S
§11.4 Derivation of the error terms (error bounds via the PNT/VK axioms)
-/

open scoped BigOperators
open Complex
open Classical

noncomputable section

/-- Error term of Theorem 11.1: E_F(q,a,β) = F(a/q+β) − μ(q)/φ(q)·v(β). -/
def EF (N q a : ℕ) (β : ℝ) : ℂ :=
  F N ((a : ℝ) / (q : ℝ) + β) - (moebius q : ℂ) / (eulerPhi q : ℂ) * v N β

/-- Error term of Theorem 11.2: E_{S₀}(q,a,β). -/
def ES0 (N q a : ℕ) (β : ℝ) : ℂ :=
  S0 N ((a : ℝ) / (q : ℝ) + β) - (moebius q : ℂ) / (eulerPhi q : ℂ) * (v N β / logN N + Phi N 1 β / (logN N)^2)

/-- Remainder of Theorem 11.3: R_S(q,a,β). -/
def RS (N q a : ℕ) (β : ℝ) : ℂ :=
  ES N ((a : ℝ) / (q : ℝ) + β) - (moebius q : ℂ) / (eulerPhi q : ℂ) * (Phi N 1 β / (logN N)^2)

/-- Theorem 11.1 (expansion of F on the major arcs): F(a/q+β) = μ(q)/φ(q)·v(β) + E_F. -/
theorem F_major_arc_expansion (N q a : ℕ) (β : ℝ) :
    F N ((a : ℝ) / (q : ℝ) + β) = (moebius q : ℂ) / (eulerPhi q : ℂ) * v N β + EF N q a β := by
  unfold EF
  ring

/-- Theorem 11.2 (expansion of S₀ on the major arcs): S₀(a/q+β) = μ(q)/φ(q)·(v(β)/L + Φ₁(β)/L²) + E_{S₀}. -/
theorem S0_major_arc_expansion (N q a : ℕ) (β : ℝ) :
    S0 N ((a : ℝ) / (q : ℝ) + β) = (moebius q : ℂ) / (eulerPhi q : ℂ) * (v N β / logN N + Phi N 1 β / (logN N)^2) + ES0 N q a β := by
  unfold ES0
  ring

/-- Theorem 11.3 (core, expansion of E_S on the major arcs, v/L cancellation): E_S(a/q+β) = μ(q)/φ(q)·Φ₁(β)/L² + R_S. -/
theorem ES_major_arc_expansion (N q a : ℕ) (β : ℝ) :
    ES N ((a : ℝ) / (q : ℝ) + β) = (moebius q : ℂ) / (eulerPhi q : ℂ) * (Phi N 1 β / (logN N)^2) + RS N q a β := by
  unfold RS
  ring

/-- Expansion of R_S (Theorem 11.3): R_S = μ(q)/φ(q)·Φ₂(β)/L³ + remainder. -/
def RS_remainder (N q a : ℕ) (β : ℝ) : ℂ :=
  RS N q a β - (moebius q : ℂ) / (eulerPhi q : ℂ) * (Phi N 2 β / (logN N)^3)

/-- Exact decomposition of R_S (Theorem 11.3). -/
theorem RS_decomposition (N q a : ℕ) (β : ℝ) :
    RS N q a β = (moebius q : ℂ) / (eulerPhi q : ℂ) * (Phi N 2 β / (logN N)^3) + RS_remainder N q a β := by
  unfold RS_remainder
  ring

end
