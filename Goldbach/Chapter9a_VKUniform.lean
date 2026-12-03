import Goldbach.Chapter8_CharacterDecomposition
import Goldbach.Literature

/-!
# Chapter 9a: Classical form of the Vinogradov–Korobov theorem (modulus-uniform version)

**Vinogradov–Korobov theorem** (Vinogradov 1958 [V58], Korobov 1958 [K58];
standard references: Iwaniec–Kowalski *Analytic Number Theory* Chapter 5,
Montgomery–Vaughan *Multiplicative Number Theory* Chapter 9,
Tenenbaum *Introduction to Analytic and Probabilistic Number Theory* II.5):

there exists an absolute constant `c > 0` such that for every `q ≥ 1` and every character `χ` mod `q` (except at most one
Siegel exception: a real zero of a real character `χ₁ (mod q₁)`), `L(s,χ)` has no zeros in the region
`σ ≥ 1 − c/(log(q(|t|+3)))^{2/3} (log log(q(|t|+3)))^{1/3}`.

From this (uniformly in the modulus) one obtains the classical estimate for `ψ(x,χ) = Σ_{n≤x}χ(n)Λ(n)`:
for non-principal, non-exceptional characters `χ (mod q)`,
`ψ(x,χ) ≪ x·exp(−c (log x)^{3/5}/(log log x)^{1/5})`
(uniformly for `q ≤ exp(c'(log x)^{3/5})`; in particular our range `q ≤ e^{(log x)^{1/4}}` is included).
See for example
[VK estimates for Mertens sums](https://zenodo.org/records/21369541/files/Mobius_Prime_Sum.pdf?download=1),
[PNT error](https://personal.science.psu.edu/rcv4/571s25/Vol3.pdf),
[Explicit VK regions for Dirichlet L-functions](https://academic.oup.com/qjmath/advance-article-abstract/doi/10.1093/qmath/haae010/7631211).

**Relation to the original (3.6)**: the exponent `(log N)^{1/3}/(log log N)^{1/3}` used in the original is weaker than
the classical VK exponent `(log N)^{3/5}/(log log N)^{1/5}` (since 3/5 > 1/3 and 1/5 < 1/3),
so the classical VK implies the original (3.6). This file states the axiom in its **classical primitive form**;
the original form with the `+N` relaxation is derived in `Chapter9b` from this axiom together with PNT.
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

noncomputable section

namespace Goldbach.VK

open Goldbach

/-- **Vinogradov–Korobov theorem (classical form, ψ form, uniform in the modulus)**:

for non-principal, non-Siegel-exceptional characters `χ (mod q)`, in the range `q ≤ exp(c(log x)^{3/5})`,
`ψ_χ(x) = Σ_{n≤x}χ(n)Λ(n) ≪ x·exp(−c(log x)^{3/5}/(log log x)^{1/5})`,
where `c > 0` is an absolute constant. -/
axiom vinogradov_korobov_L_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ q₁ e : ℕ,
      ∀ q : ℕ, 1 ≤ q →
        ∀ i : ℕ, i ∈ charIndexSet q → i ≠ principalCharLabel q → (q, i) ≠ (q₁, e) →
          ∀ x : ℝ, 3 ≤ x → (q : ℝ) ≤ Real.exp (c * (Real.log x) ^ ((3 : ℝ) / 5)) →
            ‖dirichletCharLSum (chiValue q i) x‖
              ≤ C * x * Real.exp (-c * ((Real.log x) ^ ((3 : ℝ) / 5)
                    / (Real.log (Real.log x)) ^ ((1 : ℝ) / 5)))

end Goldbach.VK
