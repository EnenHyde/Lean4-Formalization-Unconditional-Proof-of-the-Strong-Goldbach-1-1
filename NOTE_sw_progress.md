# Prop 17.9 (`Sw_weighted_kappa_sum_axiom`) — proof development status (WIP module)

This note records the state of the work-in-progress module
`Goldbach/SwWeighted.lean` (not imported by `Goldbach.lean` yet; it does not enter the
`strong_goldbach_conjecture` dependency chain — `Sw_weighted_kappa_sum_axiom` is an
independent paper result of §17.4).

## Statement being targeted (paper Prop 17.9, (17.12))

`Σ_k κ(k)·𝔖(N+k)·(N+k)/L² = o(N/L)`.

## What is fully proved in the WIP module (0 `sorry`, 0 new axioms)

1. **Euler product → squarefree divisor expansion of the singular series**
   `singularSeries_eq_powerset_sum`, `powerset_sum_eq_divisor_sum`,
   `singularSeries_eq_divisor_sum`:
   for `M ≥ 1`,
   `𝔖(M) = 2C₂·1_{2|M}·Σ_{d odd squarefree, d|M} 1/φ₂(d)`, `φ₂(d) = ∏_{p|d}(p−2)`.
2. **Reindexing and double-sum reduction**
   `SwTerm`, `SwTerm_sub`, `symPartialSum_sw_eq_range`, `singularSeries_mul_eq`,
   `divisors_filter_eq`, `divisor_sum_eq_constant`, and the main algebraic identity
   `Sw_eq_double_sum`:
   `Sw_N = (2C₂/L²)·Σ_{d odd squarefree, d≤N} (1/φ₂(d))·T_d`,
   `T_d = Σ_{m ≡ 0 (2d), m ≤ 2N} κ(m−N)·m`.
   With the triangle-inequality form `Sw_abs_le_double_sum`, the remaining task is
   exactly a bound for the weighted class sums `T_d`.
3. **Minor-arc distance lemmas** (used for the Dirichlet-kernel / class-sum bound)
   * `arcHalfWidth_le_distToInteger_of_mem_minorArcs`: every reduced `a/q` with `q ≤ P`
     keeps distance `≥ Δ_q = 1/(qQ)` from the minor arcs;
   * `inv_mul_paramQ_le_distToInteger_add_rat`, `inv_mul_paramQ_le_distToInteger_shift`:
     for `x ∈ 𝔪`, `0 ≤ b < m`, `m ≤ P`: `dist(x + b/m, ℤ) ≥ 1/(mQ)`
     (the rational reduction uses `Rat.den_dvd`, `Rat.num_div_den`, `Rat.reduced`).
4. **Abel (summation-by-parts) bound** `abs_sum_range_succ_mul_cexp_le`:
   for `‖x‖ = 1`, `x ≠ 1`, `‖Σ_{j<J}(j+1)x^{j+1}‖ ≤ 4J/‖1−x‖`
   (one factor of the denominator, as needed for the class-sum estimate).

## Remaining gap (honest statement)

The last step is paper **Lemma 17.9a**:
`|Σ_{k≡a(m), |k|≤N} κ(k)(N+k)| ≪ m·Q·polylog(N)` for `1 ≤ m ≤ 2P`.
The paper's proof sketch ("distance computation") bounds the derivative part explicitly but
does not detail the cancellation in the `N·S_N^{(m)}` term (nor the count of major-arc
components), so it cannot be transcribed literally. The package currently has the
following related, *proved* tools that are expected to suffice after further work:
`kappa_total_sum_bound` (`|Σ_k κ(k)| ≪ 1/P`, i.e. Φ(1)), `symPartialSum_kappa_mul_N_add_k_bound`
(`|Σ_k κ(k)(N+k)| ≪ N/P`, i.e. Φ(2)), the odd/even κ-moment theorems
(`kappa_odd_moment_zero`, `kappa_moment_bound`, `kappa_even_moment_bound`), and the
Dirichlet-kernel truncation lemmas of Chapter 17/18.

Until this bound is supplied, `Sw_weighted_kappa_sum_axiom` remains in
`Goldbach/Chapter20b_TypeITargets.lean` and the WIP module is *not* imported into
`Goldbach.lean`. The module is nevertheless kept in the repository (and in the SHA-256
manifest) so that the verified steps are preserved and reproducible.
