# Prop 17.9 (`Sw_weighted_kappa_sum_axiom`) — proof development status (WIP module)

This note records the state of the work-in-progress module
`Goldbach/SwWeighted.lean` (not imported by `Goldbach.lean` yet; it does not enter the
`strong_goldbach_conjecture` dependency chain — `Sw_weighted_kappa_sum_axiom` is an
independent paper result of §17.4).

## Statement being targeted (paper Prop 17.9, (17.12))

`Σ_k κ(k)·𝔖(N+k)·(N+k)/L² = o(N/L)`.

**Scope convention (even targets only).** Goldbach's conjecture only concerns even numbers, so all
the `N`-asymptotics used for the main theorem are taken along **even** `N` (and `N+k` even, resp.
`2 | N+k`). For even `N` and odd `d`, the manuscript's parity merge
`k ≡ −N (d) ∧ 2 | N+k ⟺ k ≡ −N (2d)` is automatic, which is the form used in §17.4, Step 3.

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
5. **Arithmetic-progression orthogonality** `sum_range_e_div_eq`:
   for `m ≥ 1`, `Σ_{b<m} e(cb/m) = m` if `m | c`, else `0`.
6. **Class sums as shifted Dirichlet kernels** (finite form of paper (2251)):
   `shift_kernel_class_sum` and `class_sum_cexp_eq_shifted_kernel`:
   `Σ_{b<q} e(−ab/q)·D_N(α + b/q) = q·Σ_{|k|≤N, k≡a (q)} e(kα)`, equivalently
   `Σ_{|k|≤N, k≡a(q)} e(kα) = (1/q)Σ_{b<q} e(−ab/q)·D_N(α + b/q)`.
   This is the exact reindexing behind Lemma 17.9a's `N·S_N^{(m)} + Σ k κ(k)` split.


## Next steps (paper §17.4 route, in progress)

The exact starting point for Lemma 17.9a is now formalized as
`classSum_eq_fullCircle_sub_majorArc`:
`C_d = N·1_{d|N} − ∫_{𝔐} classCos_d`, with
`classCos_d(α) = Σ_{m≡0 (d), m≤2N} m·cos(2π(m−N)α)`.
The proof follows the manuscript: full-circle orthogonality
(`integral_Icc_classCos`, `∫₀¹cos(2πjα) = 1_{j=0}`), the set decomposition
`[0,1] = 𝔪 ⊔ 𝔐` (`setIntegral_sdiff`), and the paper's identity
`∫_𝔪 cos = −∫_𝔐 cos` (`integral_minorArcs_eq_neg_majorArcs`).

Building on this, the plan (matching the manuscript's own estimates) is:
1. bound `∫_{𝔐} classCos_d` on the major arcs by the Abel/Dirichlet-kernel estimates
   (`abs_sum_range_succ_mul_cexp_le`, `inv_mul_paramQ_le_distToInteger_shift`,
   `arcHalfWidth_le_distToInteger_of_mem_minorArcs`), obtaining the class-sum bound
   `|C_d| ≪ dQ·(log L)^{O(1)}` of Lemma 17.9a;
2. handle `d > P` with the manuscript's sharper tail estimate
   `|C_d| ≪ N·1_{d|N} + N L^{O(1)}/d` (using the exact Ramanujan expansion
   `kappa_ramanujan_expansion` of κ, which is already proved as paper Theorem 17.1);
3. assemble `Sw = (2C₂/L²)Σ_{d odd squarefree}(1/φ₂(d))C_d = o(N/L)` and delete
   `Sw_weighted_kappa_sum_axiom` from `Chapter20b_TypeITargets.lean`.
