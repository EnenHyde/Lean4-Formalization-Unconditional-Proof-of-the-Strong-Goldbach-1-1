# Issue 1: the `dirichlet_convergence` axiom was false as stated — removed (axioms 17 → 16)

## The problem

`Goldbach/Literature.lean` contained the custom axiom

```lean
axiom dirichlet_convergence (g : ℝ → ℂ)
    (hg : eVariationOn g (Set.Icc (0 : ℝ) 1) < ⊤)
    (hcont : ContinuousAt g (0 : ℝ)) :
    Filter.Tendsto (fun J : ℕ => realIntegral (fun α => dirichletKernel J α * g α))
      Filter.atTop (nhds (g 0))
```

with `realIntegral f = ∫ x in (0:ℝ)..1, f x` (an **interval** integral, not a periodic integral).

As stated this is **false**.  The classical Dirichlet–Dini theorem for the kernel
`D_J(α) = Σ_{|k|≤J} e(kα)` on `[0,1]` gives the limit `(g(0⁺) + g(1⁻))/2`.  Counterexample:
`g(x) = x` for `x > 0`, `g(0) = 0` — bounded variation on `[0,1]`, continuous at `0`, but the
limit is `1/2 ≠ 0 = g(0)`.  (The axiom needs a periodicity/endpoint-compatibility condition
`g(1⁻) = g(0⁺)`; that is exactly what the old proof's particular function happened to satisfy.)

The axiom was used exactly once, in the proof of Theorem 17.3(i)
(`kappa_zero_moment_regularized`).  For that application the function is `minorArcsIndicator N`,
which vanishes on neighbourhoods of both `0` and `1`, so the *conclusion* was true — but an axiom
with a false statement is a soundness hazard and should not be kept.

## The fix (from the provided patch `Goldbach_issue_1.patch`, verified and adapted)

1. **`Chapter17_Ramanujan.lean`**: the false-axiom-based proof is replaced by a genuine proof from
   the **Riemann–Lebesgue lemma** (mathlib `Real.zero_at_infty_fourier`):

   * new private lemma `localization_dirichlet_integral`: for a measurable set `s` on which
     `(e x - 1)⁻¹` is integrable and `e x ≠ 1`, `∫_s D_J → 0` (because the geometric-series
     D_J = (difference of two Fourier kernels)/(e x − 1), and Fourier transforms vanish at infinity);
   * `minorArcs N` lies strictly inside `(0,1)` (`minorArcs_subset_Icc`), so `(e x − 1)⁻¹` is
     integrable there, and `e x ≠ 1` on `minorArcs N` (`e_ne_one_of_mem_minorArcs`);
   * hence `∫_{minorArcs} D_J → 0`, and `kappa_zero_moment_regularized` follows via
     `symPartialSum_kappa_eq_dirichlet_integral`.
   * The proof was compile-tested against the current package before applying; only the deprecated
     `Set.diff_subset` was renamed to `Set.sdiff_subset`.

2. **`Literature.lean`**: the axiom is deleted and replaced by a comment recording *why* (with the
   counterexample), and pointing to the new proof.

3. **`Chapter18_PoleCancellation.lean`**: a comment stating that the printed (18.2) cannot hold as
   `t → 1` because "the cut term diverges while `t^{−1+δ(t)}L^{O(1)} → 0`" is corrected: for fixed
   `N` the error bound stays *bounded*, not tends to 0.

## Consequences

* **Custom axioms: 17 → 16.**  The remaining 16 are the 8 classical inputs, the critical-strip fact
  about the opaque set `zetaZeros`, and the 8 documentation-interface axioms; see
  `AUDIT_ASSUMPTIONS.md` and `NOTE_zero_sorry_interface.md`.
* The final theorem's dependency set is unchanged (Theorem 17.3(i) is not on the final chain).
* No `sorry` was introduced; the build stays `0 sorry`, and `kappa_zero_moment_regularized` no
  longer depends on any custom axiom:
  `#print axioms kappa_zero_moment_regularized` reports only the kernel axioms
  `propext`, `Classical.choice`, `Quot.sound` (and the classical machinery used inside mathlib).

## Verification

```lean
import Goldbach.Main
#print axioms kappa_zero_moment_regularized
#print axioms strong_goldbach_conjecture
```

The second printout is unchanged by this fix; the first is now free of the (false)
`dirichlet_convergence` axiom.
