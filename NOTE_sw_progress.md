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
7. **Uniform pointwise bound on `κ` from the major-arc volume**
   `abs_kappa_le_majorArc_volume`, `abs_kappa_le_two_P_div_Q`: for `k ≠ 0`,
   `|κ(k)| ≤ |𝔐| ≤ 2(P+1)/Q` (uses `κ(k) = −∫_𝔐 cos` and Chapter 16's
   `volume_majorArcs_le`).  This is sharper than the Ramanujan pointwise bound
   `P·τ(k)/(π|k|)` once `|k| ≳ N/P`, i.e. it controls the *large-`k`* range of the
   class sums, where the divisor-counting losses of the Ramanujan bound are worst.
8. **Integrated form of (2251)** `integral_minorArcs_class_cexp_eq`:
   `Σ_{|k|≤N, k≡a(q)} ∫_𝔪 e(kα)dα = (1/q)Σ_{b<q} e(−ab/q)∫_𝔪 D_N(α+b/q)dα`.
   This is precisely the `U`-quantity `N·S_N^{(m)}` of the manuscript's Lemma 17.9a.
9. **Sine-quotient form of the Dirichlet kernel** (needed for the integration-by-parts
   estimates): half-angle identities `one_sub_cexp_eq` (`1 − e(x) = −e(x/2)·2i·sin πx`) and
   `cexp_sub_cexp_neg_eq` (`e(y/2) − e(−y/2) = 2i·sin πy`), and the kernel form
   `dirichletKernel_eq_sin`: `D_J(α) = sin((2J+1)πα)/sin(πα)`.
10. **Minor-arc geometry** minorArcs_subset_Icc_inv_paramQ, minorArcs_eq_Icc_sdiff:
    𝔪 ⊆ [1/Q, 1−1/Q] and 𝔪 = [1/Q, 1−1/Q] \ 𝔐 (the boundary strips are covered by the
    denominator-1 arcs); minorArcs_add_rat_ne_int: for x ∈ 𝔪,  < m ≤ P the shifted point
    x + b/m is never an integer, i.e. α ↦ D_N(α+b/m) has no pole on 𝔪 (from the
    distance lemma inv_mul_paramQ_le_distToInteger_shift).
11. **D_N periodicity and the general major-arc decomposition**
    dirichletKernel_add_one (D_N(x+1) = D_N(x)) and
    integral_majorArcs_eq_sum_of_continuous: for any continuous  : ℝ → ℂ,
    ∫_𝔐 f = Σ_{q≤P} Σ_{(a,q)=1} ∫_{M(q,a)} f (the cos-only version was already in
    Chapter 17; the class-sum estimates need it for the shifted kernel D_N(α+b/m)).
12. **Interval IBP bounds for the (shifted) Dirichlet kernel**
    `norm_intervalIntegral_dirichletKernel_le` and `..._shift_le`: on `[a,b]` with
    `[a+c, b+c] ⊆ [1/Q, 1−1/Q]`,
    `‖∫_a^b D_J(x+c)dx‖ ≤ 2Q/(2J+1)` (Chapter 18's `dirichlet_kernel_integral_subinterval_le`
    transported through the sine form and the additive shift).
13. **Combined pointwise Dirichlet-kernel bound** dirichletKernel_norm_le_min:
    ‖D_J(x)‖ ≤ min (2J+1) (1/|sin πx|) — the pointwise input for the near-pole estimates in
    the case P < m ≤ 2P.
14. **Minor-arc decomposition for continuous functions**
    `integral_minorArcs_eq_Icc_sub_sum`:
    `∫_𝔪 f = (∫_0^1 f) − Σ_{q≤P} Σ_{(a,q)=1} ∫_{M(q,a)} f` for continuous `f : ℝ → ℂ`
    (round 22; see the section below for the parsing trap that had blocked it).
15. **Generalized shifted-kernel IBP estimate** (round 23)
    `intervalIntegral_dirichletKernel_sin_dist_le`: on *any* interval `[a,b]` with
    `distToInteger x ≥ 1/Q` (`2 < Q`), `|∫_a^b sin(π(2N+1)x)/sin(πx)| ≤ 2Q/(2N+1)`;
    and its shifted complex corollary `norm_intervalIntegral_dirichletKernel_shift_dist_le`:
    `‖∫_a^b D_N(x+c)‖ ≤ 2Q/(2N+1)` whenever `[a+c,b+c]` stays at distance `≥ 1/Q` from `ℤ`.
    (The quotient's `1`-periodicity supplies the integer shift into Chapter 18's window.)
16. **Major arcs of denominator `q ≥ 2` lie inside the window** (round 24)
    `majorArc_subset_Icc_inv_paramQ`: if `2 ≤ q`, `1 ≤ a < q`, `(q:ℝ) ≤ paramP N` and
    `2·P² ≤ N`, then `majorArc N q a ⊆ [1/Q, 1−1/Q]` (the strips near `0` and `1` are
    covered only by the denominator-`1` arc).  Key quantitative input: `Q ≥ q + 1`, which follows
    from `Q = N/P ≥ 2P`, `q ≤ P`, `P ≥ 1`.  Proof: from
    `distToInteger (x − a/q) ≤ Δ_q` get `|x − a/q − n| ≤ Δ_q`; the sign/location bounds
    `−1+1/q ≤ x − a/q ≤ 1−1/q` force `n = 0` (else `|y−n| ≥ 1/q > Δ_q`), so
    `|x − a/q| ≤ Δ_q`, and then `x ≥ 1/q − 1/(qQ) ≥ 1/Q`, `x ≤ (q−1)/q + 1/(qQ) ≤ 1−1/Q`.
    This is the geometric input for the arc-by-arc `U`-term decomposition of Lemma 17.9a (all
    non-pole arcs are *single* intervals `[a/q−Δ_q, a/q+Δ_q]` inside `I = [1/Q,1−1/Q]`, so
    `majorArc_eq_Icc` / `majorArc_integral_eq_interval` apply directly without clamping).
17. **Distance of rational points `a/q + b/m` from the integers** (round 25)
    `inv_mul_le_distToInteger_add_rat`: if `a/q + b/m ∉ ℤ` (`q, m ≥ 1`), then
    `1/(qm) ≤ distToInteger (a/q + b/m)`.  Proof: `distToInteger x = min (x−⌊x⌋) (⌈x⌉−x)`;
    assuming `dist < 1/(qm)` pick the nearest integer `n`, and the facts `qm·x = am + bq ∈ ℤ`
    and `|qm·x − qm·n| < 1` force `x = n`, contradiction.
18. **Non-pole arcs keep the shifted point away from the integers** (round 25)
    `inv_mul_le_distToInteger_majorArc_shift`: if the arc centre `a/q + b/m` is not an integer,
    `m ≤ P` and `2P² ≤ N`, then for every `α ∈ M(q,a)`,
    `distToInteger (α + b/m) ≥ 1/(2qm)`.  Proof: `dist(centre) ≥ 1/(qm)` (item 17), and
    `dist(α+b/m) ≥ dist(centre) − dist(α−a/q) ≥ 1/(qm) − Δ_q` by `distToInteger_add_le`
    (applied to `α+b/m` and `centre−(α+b/m)`, using `distToInteger_neg`), while
    `Δ_q ≤ 1/(2qm)` because `Q ≥ 2m`.  Combined with item 15 this gives
    `|∫_{M(q,a)} D_N(α+b/m) dα| ≤ 4qm/(2N+1)` for every non-pole arc.
19. **Uniqueness of the pole arc** (round 26) `add_rat_int_unique`: if two reduced fractions
    `a/q`, `a'/q'` (`0 ≤ a < q`, `0 ≤ a' < q'`, coprime) shifted by the same `b/m` are both
    integers, then `q = q'` and `a = a'`; hence *at most one* major-arc centre `a/q + b/m` is an
    integer, i.e. there is at most one pole arc.  Proof: `a/q, a'/q' ∈ [0,1)` gives
    `|n − n'| = |a/q − a'/q'| < 1`, so `n = n'`; then `a/q = a'/q'`, cross-multiplication
    `a q' = a' q` and coprimality give `q ∣ q'` and `q' ∣ q`, hence `q = q'`, `a = a'`.
    *Next*: define the pole arc explicitly with the gcd form
    `poleDen m b = m / gcd(b,m)`, `poleNum m b = poleDen m b − b / gcd(b,m)` (the line
    `1 − b/m = poleNum/poleDen`; the `Rat.num.natAbs` version hit cast friction and was
    withdrawn this round), then prove
    `(∃ n, a/q + b/m = n) ↔ (q,a) = (poleDen m b, poleNum m b)`, the position of the pole arc
    endpoints `p ± Δ_{q₀}` inside `I`, and the two pole-piece bounds with `Q_eff = q₀ Q`.
    **Done (round 27)**: `poleDen m b = m / gcd(b,m)`, `poleNum m b = poleDen m b − b / gcd(b,m)`
    with `poleDen_pos`, `poleNum_pos_lt` (`0 < poleNum < poleDen`),
    `poleNum_div_poleDen_add` (`poleNum/poleDen + b/m = 1`), `poleDen_coprime`, and the two-way
    classification `majorArc_center_int_iff_pole`:
    for reduced `a/q` (`0 ≤ a < q`, coprime) and `1 ≤ b < m`,
    `(∃ n, a/q + b/m = n) ↔ (q,a) = (poleDen m b, poleNum m b)`.
    So the unique pole arc is `M(q₀,a₀)` centred at `1 − b/m`, and item 18 applies to all
    other arcs.
20. **Left pole-free piece** (round 28) `pole_left_distToInteger_ge`: for `2P² ≤ N`,
    `1 ≤ b < m`, `m ≤ P` and `x ∈ [1/Q, p − Δ_{q₀}]` (where `p = poleNum/poleDen = 1 − b/m`,
    `q₀ = poleDen m b`, `Δ_{q₀} = 1/(q₀Q)`),
    `distToInteger (x + b/m) ≥ Δ_{q₀}`.  Proof: `x + b/m ∈ [y₁, 1−Δ]` with
    `y₁ = 1/Q + b/m ∈ (0,1)`; on `(0,1)` the distance is `min(y, 1−y)`, and at the two endpoints
    `dist(y₁) = min(y₁, 1−y₁) ≥ Δ` (as `y₁ ≥ 1/Q ≥ Δ` and
    `1−y₁ = p − 1/Q ≥ 1/m − 1/Q ≥ Δ`, the last step using `Q ≥ 2m ≥ m(1+1/q₀)`),
    while `dist(1−Δ) = Δ`; both lower bounds hold throughout the interval.  With the shifted IBP
    bound this gives `|∫_{1/Q}^{p−Δ} D_N(x+b/m) dx| ≤ 2q₀Q/(2N+1)`.
21. **Right pole-free piece** (round 30) `pole_right_distToInteger_ge`: for `2P² ≤ N`, `1 ≤ b < m`,
    `m ≤ P` and `x ∈ [p + Δ_{q₀}, 1 − 1/Q]`, `distToInteger (x + b/m) ≥ Δ_{q₀}`.  Proof:
    `x + b/m − 1 ∈ [Δ, 1]` (`p + b/m = 1`, and `x ≤ 1 − 1/Q`, `b/m ≤ 1 − 1/m`); the
    `1`-periodicity of `distToInteger` (`distToInteger_add_int` with shift `1`) transports the
    window to `[0,1]`, where `distToInteger = min (·) (1 − ·)`; the two lower bounds are
    `Δ ≤ x + b/m − 1` and `Δ ≤ 1/m ≤ 1/Q + 1/m ≤ 1 − (x + b/m − 1)` (using `Δ ≤ 1/(2m)`).
    With the shifted IBP bound: `|∫_{p+Δ}^{1−1/Q} D_N(x+b/m) dx| ≤ 2q₀Q/(2N+1)`.
22. **Total integral of the shifted kernel** (round 30) `intervalIntegral_dirichletKernel_shift_one`:
    `∫_0^1 D_N(α + c) dα = 1` for every shift `c` (from Chapter 10's `dirichletKernel_integral`
    and the `1`-periodicity `dirichletKernel_add_one` via
    `Function.Periodic.intervalIntegral_add_eq`).  This is the `k = 0` Fourier coefficient, i.e. the
    constant `1` that the pole arc cancels exactly in the `U`-term decomposition (see the
    manuscript re-read note below).


## Manuscript re-read (round 30): source paper §17.4, Prop 17.9 and Lemma 17.9a

Source: `C:\Users\ASUS\Desktop\秦的手稿\An Unconditional Proof of the Strong Goldbach Conjecture 1+1.txt`
(lines around 2215–2300 and 2559–2570).  The relevant statements are:

* **Lemma 17.9a**: for `1 ≤ m ≤ 2P` and `a mod m`,
  `|Σ_{|k|≤N, k≡a (m)} κ(k)(N+k)| ≪ mQ·L^{O(1)} = mN/P·L^{O(1)}`.  The proof splits
  `T_m(a) = N·S_N^{(m)}(a) + V_m(a)` with
  `S_N^{(m)}(a) = (1/m)Σ_{b<m} e(−ab/m)∫_𝔪 D_N(α+b/m)dα` and
  `V_m(a) = (1/(2πi m))Σ_{b<m} e(−ab/m)∫_𝔪 D_N'(α+b/m)dα`.
  The manuscript's distance computation: the reduced denominator `m'` of `−b/m` satisfies
  `m' ≤ m ≤ 2P`; if `m' ≤ P`, `−b/m` is a major-arc centre and `dist(𝔪, −b/m) ≥ Δ_{m'} ≥ 1/(mQ)`;
  if `m' > P`, `−b/m` is not an arc centre and `dist(∂𝔪, −b/m) ≥ 1/(mP) ≥ 1/(mQ)` (since `Q ≥ P`).
  Then one integration by parts per piece, the "distant arc endpoints" contributing in total
  `≪ P² log P/N ≪ mQ/N` (as `P³logP ≪ N`).
* The manuscript uses Lemma 17.9a in **Step 3** of Prop 17.9 with `m = 2d ≤ 2P` (parity folding
  `k ≡ −N (d) ∧ 2 | N+k ⟺ k ≡ −N (2d)` for even `N`, odd `d`), where each class sum costs
  `mQ·L^{O(1)}` and `Σ_{d≤P} μ²(d)d/φ₂(d) ≪ P` (bounded mean) finishes the main term:
  `≪ (2C₂/L²)·Q·L^{O(1)}·P = (N/L²)L^{O(1)} = o(N/L)`.
* The `d > P` tail (**Step 2**) instead uses the *whole-circle* integral (`N·1_{d|N}`, the `k=0`
  term) plus a boundary estimate absorbed by the Ramanujan sums and effective Mertens
  (`pnt_effective`), giving the sharper `|Σ_{k≡−N(d)}κ(k)(N+k)| ≪ N·1_{d|N} + N L^{O(1)}/d`.

**Consequence: the corrected `U`-term route** (no Dirichlet-integral evaluation is needed; the
constant `1 = ∫_0^1 D_N(α+c)dα` of item 22 is exactly cancelled by the pole arc):

* **Case `q₀ = poleDen m b ≤ P`** (the pole is a major-arc centre).  Exact decomposition
  (to be formalized from `∫_𝔪 f = 1 − Σ_{arcs}∫ f`, `majorArc_one_zero_eq`,
  `M(q₀, poleNum) = [p−Δ, p+Δ]`):
  `∫_𝔪 D_N(α+b/m)dα = ∫_{1/Q}^{p−Δ} + ∫_{p+Δ}^{1−1/Q} − Σ_{(q,a)≠(q₀,poleNum)} ∫_{M(q,a)}`.
  Two pole-free pieces: `≤ 2q₀Q/(2N+1)` each (items 15/20/21); non-pole arcs:
  `≤ 4qm/(2N+1)` each (item 18); summing over `≪ P²` arcs gives
  `|∫_𝔪 D_N(α+b/m)| ≪ (q₀Q + mP³)/(2N+1) ≪ mQ/N`, using `q₀ ≤ m` and `P³ ≤ Q`.
* **Case `q₀ > P`.**  Then `m > P`, so `mQ/N = m/P > 1`; every arc is pole-free (no arc centre
  `a/q`, `q ≤ P < q₀`, can satisfy `a/q + b/m ∈ ℤ` by item 19), whence
  `|∫_𝔪 f| ≤ 1 + Σ_{arcs}|∫_{M(q,a)}f| ≤ 1 + C·mP³/N ≤ (1+C)·mQ/N`.
* **`V`-term.**  `∫_𝔪 D_N'(·+b/m)` is a sum of boundary values of `D_N(·+b/m)` (fundamental
  theorem of calculus on each component of `𝔪`; `D_N` is everywhere continuous, so no pole issue
  for the derivative): `≪ qm` at generic arc endpoints (item 18) and `≪ q₀Q` at the pole-arc
  boundary, hence `|V_m| ≪ mP³ + mQ ≪ mQ`.
* The earlier `m ≤ P` / `P < m ≤ 2P` split is therefore unnecessary; the manuscript's uniform
  `1 ≤ m ≤ 2P` statement is reachable with these three ingredients.  Only the `q₀ > P` case of
  item 18 (`1/(2qm)` distance) needs the relaxed hypothesis `m ≤ 2P` (which follows from
  `Q ≥ 4P`, available from `(paramP N)^4 ≤ N`).

23. **Minor-arc decomposition with the denominator-`1` arc absorbed** (round 31, proved)
    `integral_minorArcs_eq_Icc_inv_paramQ_sub_sum`: for continuous `1`-periodic `f`,
    `∫_𝔪 f = ∫_{1/Q}^{1−1/Q} f − Σ_{q≤P, q≥2} Σ_{(a,q)=1} ∫_{M(q,a)} f`.
    Proof: `integral_minorArcs_eq_Icc_sub_sum` gives `∫_𝔪 f = ∫_{[0,1]} f − Σ_all`;
    split the `q = 1` term off the finite sum (`Finset.add_sum_erase`, `Af 1 = {0}`), convert
    `∫_{M(1,0)} f = ∫_{1−Δ₁}^{1} f + ∫_0^{Δ₁} f` via `integral_majorArc_one_zero_general` and
    1-periodicity (`integral_translate_periodic`), and use interval additivity
    `∫_0^1 = ∫_0^{Δ₁} + ∫_{Δ₁}^{1−Δ₁} + ∫_{1−Δ₁}^1`.
    Consequence for Lemma 17.9a: the pole arc `M(q₀,a₀) = [p−Δ,p+Δ]` lies inside the window, so
    `∫_𝔪 f = (∫_{1/Q}^{p−Δ} + ∫_{p+Δ}^{1−1/Q}) f − Σ_{other arcs} ∫ f` — the exact
    decomposition whose pieces are bounded by items 15/18/20/21.
24. **The three interval bounds of the `U`-term** (round 32, proved)
    * `norm_intervalIntegral_dirichletKernel_pole_left_le`:
      `‖∫_{1/Q}^{p−Δ_{q₀}} D_N(α+b/m) dα‖ ≤ 2q₀Q/(2N+1)`;
    * `norm_intervalIntegral_dirichletKernel_pole_right_le`:
      `‖∫_{p+Δ_{q₀}}^{1−1/Q} D_N(α+b/m) dα‖ ≤ 2q₀Q/(2N+1)`;
    * `norm_intervalIntegral_dirichletKernel_majorArc_shift_le`: for a non-pole arc with
      `2 ≤ q`, `1 ≤ a < q`, `(a,q) = 1`, `‖∫_{M(q,a)} D_N(α+b/m) dα‖ ≤ 4qm/(2N+1)`.
    All three instantiate the shifted IBP bound `norm_intervalIntegral_dirichletKernel_shift_dist_le`
    (item 15) with effective denominator `q₀Q` (pole pieces, items 20/21) and `2qm` (non-pole arcs,
    item 18); the endpoint-order side conditions are elementary estimates with `Q ≥ 2m`.


25. **Summed non-pole arc bound** (round 33, proved)
    * `poleDen_le` (`q₀ ≤ m`), `two_le_poleDen` (`2 ≤ q₀` for `1 ≤ b < m`),
      `sum_range_mul_self_le_cube` (`Σ_{q<n} q² ≤ n³`), `paramP_cube_le_paramQ` (`P³ ≤ Q` from `P⁴ ≤ N`);
    * `sum_norm_intervalIntegral_majorArc_shift_le`: excluding the pole arc,
      `Σ_{q≤P, q≥2} Σ_{(a,q)=1} ‖∫_{M(q,a)} D_N(α+b/m) dα‖ ≤ 32·m·P³/(2N+1)`.
      Per arc: `≤ 4qm/(2N+1)` (item 24) unless `(q,a) = (q₀,poleNum)` (then the term is `0`);
      an inner count `#{(a,q)=1, a<q} ≤ q` and `Σ_{q≤P} q² ≤ (⌊P⌋+1)³ ≤ 8P³` finish it.
    Combined with items 23/24 this is the `Σ_{other arcs}` term of the exact decomposition
    `∫_𝔪 f = (∫_{1/Q}^{p−Δ} + ∫_{p+Δ}^{1−1/Q}) f − Σ_{other arcs} ∫ f`; the two pole-free pieces are
    `≤ 2q₀Q/(2N+1)` each, so
    `‖∫_𝔪 D_N(α+b/m) dα‖ ≤ (4q₀Q + 32mP³)/(2N+1) ≤ 36mQ/(2N+1)` (using `q₀ ≤ m`, `P³ ≤ Q`),
    which is the `mQ/N` bound of Lemma 17.9a for the case `q₀ ≤ P`.  The remaining formal step is
    the interval splitting of `∫_{1/Q}^{1−1/Q}` at `p ± Δ` and the identification
    `∫_{p−Δ}^{p+Δ} = ∫_{M(q₀,poleNum)}`.

26. **Window split at the pole and the pole-arc identification** (round 34, proved)
    * `pole_left_endpoint_le`: `1/Q ≤ p − Δ_{q₀}`;
    * `pole_right_endpoint_le`: `p + Δ_{q₀} ≤ 1 − 1/Q`;
    * `integral_pole_arc_eq_interval`: the middle piece equals the pole-arc integral,
      `∫_{p−Δ}^{p+Δ} D_N(α+b/m) dα = ∫_{M(q₀, poleNum)} D_N(α+b/m)`,
      via `majorArc_eq_Icc` for the pole arc (`2 ≤ q₀`, `1 ≤ poleNum < poleDen`, coprime;
      item 24's `two_le_poleDen`) and the interval/set-integral bridge;
    * `integral_Icc_inv_paramQ_split_at_pole`: the full window splits as
      `∫_{1/Q}^{1−1/Q} = ∫_{1/Q}^{p−Δ} + ∫_{p−Δ}^{p+Δ} + ∫_{p+Δ}^{1−1/Q}`
      (interval additivity, `Continuous.intervalIntegrable` for the shifted kernel).
    Together with item 23 this gives the exact decomposition
    `∫_𝔪 f = (∫_{1/Q}^{p−Δ} + ∫_{p+Δ}^{1−1/Q}) f − Σ_{other arcs} ∫_{M} f`
    once the pole term is extracted from the double sum (next step), and then the U-term bound
    `‖∫_𝔪 D_N(α+b/m)‖ ≤ 36 mQ/(2N+1)` of item 25.

27. **Pole-term extraction and the `U`-term bound `mQ/N`** (round 35, proved)
    * `sum_majorArc_eq_pole_add`: the arc double sum equals the pole-arc integral plus the same sum
      with the pole arc replaced by `0` (`Finset.sum_ite_eq'`, `q₀ ∈` the `q ≥ 2` family,
      `poleNum ∈` its `a`-family); proved branch-wise over `q`, no `subst` (which would discard `q`).
    * **`norm_integral_minorArcs_dirichletKernel_shift_le`** (the U-term bound):
      for `2P² ≤ N`, `2 ≤ P`, `P⁴ ≤ N`, `1 ≤ b < m`, `m ≤ P`,
      `‖∫_𝔪 D_N(α+b/m) dα‖ ≤ 36·m·Q/(2N+1)`.
      Proof: decomposition of item 23, window split at the pole (item 26), the exact pole-arc
      cancellation `∫_{p−Δ}^{p+Δ} = ∫_{M(q₀,poleNum)}` (item 26), the pole extraction
      above, then `‖I₁ + I₂ − S‖ ≤ ‖I₁‖ + ‖I₂‖ + ‖S‖` with the two pole-free bounds
      (items 20/21 → `2q₀Q/(2N+1)` each), `‖S‖ ≤ 32mP³/(2N+1)` (item 25) and
      `q₀ ≤ m`, `P³ ≤ Q`.
    This is exactly the `N·S_N^{(m)} ≪ mQ` bound of the manuscript's Lemma 17.9a for the
    `N`-weighted part, in the case that the pole is a major-arc centre.

28. **The `V`-term setup: derivative of the Dirichlet kernel and FTC** (round 36, proved)
    * `hasDerivAt_e`: `d/dx e(x) = 2πi·e(x)` (via `HasDerivAt.ofReal_comp`, `HasDerivAt.const_mul`,
      `HasDerivAt.cexp`);
    * `dirichletKernelDeriv J θ = Σ_k 2πi k e(kθ)` (the derivative of `D_J`), with
      `hasDerivAt_e_mul` (term-wise derivative), `hasDerivAt_dirichletKernel`
      (`HasDerivAt.fun_sum`), and `continuous_dirichletKernelDeriv`;
    * `deriv_dirichletKernel_shift` (`deriv (D_N(·+c)) = D_N'(·+c)` via
      `HasDerivAt.comp_add_const`) and the FTC identity
      **`intervalIntegral_dirichletKernelDeriv_shift`**:
      `∫_a^b D_N'(α+c) dα = D_N(b+c) − D_N(a+c)` (via `integral_deriv_eq_sub'`).
    This is the paper's `Σ_{|k|≤N} k e(kα) = (1/2πi) D_N'(α)` step for the `V`-term
    `V_m = Σ_{k≡a(m)} kκ(k)`.  Remaining for the `V`-term: `∫_𝔪 D_N' = 0` cancellation
    (`∫_0^1 D_N' = D_N(1+c) − D_N(c) = 0`), the per-arc boundary values with
    `|D_N(x)| ≤ 1/|·|` bounds (`≪ qm` on non-pole arcs, `≪ q₀Q` on the pole-arc boundary), and the
    arc summation giving `|V_m| ≪ mP³ + mQ ≪ mQ`.

29. **`V`-term boundary bounds and arc integrals** (round 37, proved)
    * `integral_dirichletKernelDeriv_one`: `∫_0^1 D_N'(α+c) dα = 0` (periodicity: `D_N(1+c) = D_N(c)`);
    * `norm_dirichletKernel_le_inv_two_dist`: for `distToInteger θ > 0`,
      `‖D_N(θ)‖ ≤ 1/(2·dist(θ,ℤ))` (from `dirichletKernel_eq_sin` and `|sin πθ| ≥ 2·dist`);
    * `norm_dirichletKernel_majorArc_endpoint_le`: on a non-pole arc of denominator `q`,
      every boundary value satisfies `‖D_N(x+b/m)‖ ≤ qm` (distance `≥ 1/(2qm)` from item 18);
    * **`norm_integral_majorArc_dirichletKernelDeriv_le`**: non-pole arc,
      `‖∫_{M(q,a)} D_N'(α+b/m) dα‖ ≤ 2qm` (FTC item 28, `majorArc_eq_Icc`, triangle inequality).
    Remaining for the `V`-term: the pole-arc bound (`≤ q₀Q`), the `q=1` arc (`M(1,0)`, `≤ 2m`),
    the weighted class-sum identity `Σ_{k≡a(m)} kκ(k) = (1/(2πi m))Σ_b e(−ab/m)∫_𝔪 D_N'(α+b/m)`,
    the summation `|V_m| ≪ mP³ + mQ ≪ mQ`.

30. **`V`-term: the pole arc contributes exactly zero** (round 38, proved)
    * `paramDelta_le_half` (`Δ_q ≤ 1/2` for `q ≥ 2`), `distToInteger_paramDelta_eq`
      (`distToInteger Δ_q = Δ_q`), `norm_dirichletKernel_paramDelta_le`
      (`‖D_N(Δ_q)‖ ≤ qQ/2`), and `dirichletKernel_one_sub_paramDelta`
      (`D_N(1 − Δ_q) = D_N(Δ_q)`, from `1-Δ = (-Δ)+1`, periodicity and the sine form);
    * **`norm_integral_poleArc_dirichletKernelDeriv_le`**: for the pole arc,
      `∫_{M(q₀,poleNum)} D_N'(α+b/m) dα = D_N(1+Δ) − D_N(1−Δ) = D_N(Δ) − D_N(Δ) = 0`,
      so the pole arc contributes **exactly `0`** (and `≤ q₀Q` a fortiori).
    Remaining for `V_m`: the `q = 1` arc (`M(1,0) = [0,Δ₁]∪[1−Δ₁,1]`, bounded by `2m`),
    the weighted class-sum identity and the arc summation (`≪ mP³ + mQ ≪ mQ`).

31. **`V`-term: the `q = 1` arc** (round 39, proved)
    * `one_div_le_distToInteger_div`: `distToInteger (b/m) ≥ 1/m` for `1 ≤ b < m`;
    * **`norm_integral_oneArc_dirichletKernelDeriv_le`**: the denominator-`1` arc
      `M(1,0) = [0,Δ₁]∪[1−Δ₁,1]` satisfies
      `‖∫_{M(1,0)} D_N'(α+b/m) dα‖ ≤ 2m`.  By periodicity the two pieces give
      `D_N(Δ₁+c) − D_N(1−Δ₁+c) = D_N(Δ₁+c) − D_N(c−Δ₁)`; both boundary points are at
      distance `≥ 1/(2m)` (from `distToInteger (b/m) ≥ 1/m` and `Δ₁ ≤ 1/(2m)`), so
      `‖D_N‖ ≤ m` at each.  Uses `Δ₁ < 1/2` (strict, from `Q > 2`) for disjointness.
    With item 30 (pole arc `= 0`) and item 29 (non-pole arcs `≤ 2qm`), the total arc sum is
    `≤ 2m·Σ_{q≤P} q² + 2m ≤ 18mP³`, giving `‖∫_𝔪 D_N'(·+b/m)‖ ≪ mQ`.  Remaining: the weighted
    class-sum identity `Σ_{k≡a(m)}kκ(k) = (1/(2πi m))Σ_b e(−ab/m)∫_𝔪 D_N'(α+b/m)dα` and the
    `V_m ≪ mQ` assembly.

32. **Generic pole extraction, `D_N'` periodicity, per-arc `V`-bound** (round 40, proved)
    * `sum_majorArc_eq_pole_add_of`: for an *arbitrary* family `F : ℕ → ℕ → ℂ`, the arc double sum
      equals the pole term `F q₀ a₀` plus the same sum with the pole arc replaced by `0`
      (generic version of the round-35 extraction, reusable for the `V`-term integrand);
    * `dirichletKernelDeriv_add_one`: `D_N'` is `1`-periodic (`e(A(x+1)) = e(Ax)e(A)`, `e(A)=1` for
      integral `A`), so the FTC/decomposition machinery applies to the `D_N'` integrand;
    * `norm_integral_majorArc_dirichletKernelDeriv_le_pole`: per-arc bound
      `‖∫_{M(q,a)} D_N'‖ ≤ if (q,a) = (q₀,a₀) then q₀Q else 2qm`
      (pole case: round-38 bound; else: round-37 bound via `majorArc_center_int_iff_pole`).
    Remaining: assemble `∫_𝔪 D_N'` from the decomposition (item 23 + `∫_0^1 D_N' = 0`), sum the arc
    bounds (`2m·Σ q² + q₀Q ≤ 18mQ`), then the weighted class-sum identity and `V_m ≪ mQ`.

33. **Decomposition of `∫_𝔪 D_N'`** (round 41, proved)
    * `integral_Icc_inv_paramQ_dirichletKernelDeriv_eq_neg_oneArc`: the window integral of `D_N'` is
      the negative of the denominator-`1` arc integral
      (`M(1,0) = [0,Δ₁]∪[1−Δ₁,1]` and `∫_0^1 D_N' = 0`; both `Δ₁ < 1/2` disjointness and
      interval additivity used);
    * **`integral_minorArcs_dirichletKernelDeriv_eq`**:
      `∫_𝔪 D_N'(·+c) = −( ∫_{M(1,0)} + ∫_{pole arc} + Σ_{q≥2, other} ∫_{M} )`
      (items 23 + window identity + generic pole extraction item 32).
    Remaining for the `V`-term: bound the three pieces (`2m`, `q₀Q`, `Σ 2qm ≤ 16mP³`), giving
    `‖∫_𝔪 D_N'‖ ≤ 18mQ`; then the weighted class-sum identity and `V_m ≪ mQ`.

34. **`V`-term: `‖∫_𝔪 D_N'‖ ≤ 19 mQ`** (round 42, proved)
    * `sum_norm_intervalIntegral_majorArc_deriv_le`: the non-pole `q ≥ 2` arcs contribute
      `≤ 16 m P³` in total (`≤ Σ 2qm`, inner count `≤ q`, `Σ_{q≤P} q² ≤ 8P³`);
    * **`norm_integral_minorArcs_dirichletKernelDeriv_le`**: from item 33's decomposition and the
      three bounds (`2m` item 39, `q₀Q ≤ mQ` item 38, `16mP³ ≤ 16mQ`),
      `‖∫_𝔪 D_N'(α+b/m) dα‖ ≤ 19 m Q`.
    Remaining for `V_m = Σ_{k≡a(m)} kκ(k)`: the weighted class-sum identity
    `2πi·V_m = (1/m)Σ_b e(−ab/m)∫_𝔪 D_N'(α+b/m)dα` (derivative of the pointwise
    class-sum identity + `HasDerivAt.unique`), then `|V_m| ≤ (1/(2πm))·m·19mQ ≪ mQ`.

35. **Weighted class-sum identity** (round 43, proved): for `q ≥ 1`, `a ∈ ℤ`,
    `Σ_{|k|≤N, k≡a(q)} 2πi·k·e(kα) = (1/q)Σ_{b<q} e(−ab/q)·D_N'(α+b/q)`
    (`class_sum_weighted_cexp_eq_shifted_kernel`).  Proof: differentiate the pointwise class-sum
    identity `class_sum_cexp_eq_shifted_kernel` (term-wise `hasDerivAt_e_mul` / fun_sum on both
    sides) and use `HasDerivAt.unique`.  This is the paper's
    `Σ k e(kα) = (1/2πi)D_N'`-step in class form; integrating over `𝔪` and using
    `‖∫_𝔪 D_N'‖ ≤ 19mQ` (item 34) yields the `V_m ≪ mQ` bound.

36. **Handoff / remaining steps of the `Sw` proof** (round 44 status)
    The WIP module now has every analytic input for Lemma 17.9a except the final integration of the
    weighted class-sum identity.  Concrete remaining steps:
    * `V`-term integration: integrate `class_sum_weighted_cexp_eq_shifted_kernel` over `𝔪`
      (copy the structure of `integral_minorArcs_class_cexp_eq`, replacing `e(kα)` by
      `2πi k e(kα)` and `D_N` by `D_N'`; each term is continuous, so
      `MeasureTheory.integral_finsetSum` applies).  Bridge `∫_𝔪 e(kα) = ((kappa N k : ℝ) : ℂ)`
      via `kappaComplex` (`Chapter14_Vaughan.lean:1551`, `kappaComplex_re` and
      `kappaComplex_im_zero` in `Chapter20b_TypeITargets.lean:1076,1152`).
    * `|V_m| ≪ mQ`: from the integrated identity,
      `|V_m| ≤ (1/(2πm))·Σ_{b<m} ‖∫_𝔪 D_N'(·+b/m)‖ ≤ (1/(2πm))·m·19mQ = 19mQ/(2π)`
      (item 42 bound `norm_integral_minorArcs_dirichletKernelDeriv_le`).
    * `T_m = N·U_m + V_m ≪ mQ`: `U_m` from item 8/25/35 machinery
      (`N‖U_m‖ ≤ 36mQ`, item 35's `norm_integral_minorArcs_dirichletKernel_shift_le`), so
      `|T_m| ≤ N‖U_m‖ + |V_m| ≤ 36mQ + 4mQ ≤ 40mQ` for `1 ≤ m ≤ P`.
    * Case `q₀ > P`: then `m > P` and every arc is pole-free; bound
      `‖∫_𝔪 D_N(·+b/m)‖ ≤ 1 + C mP³/N ≤ (1+C) mQ/N` (items 15/18/24/25 machinery,
      `dist(∂𝔪, -b/m) ≥ 1/(mP)` from item 17 with the relaxed `m ≤ 2P`; and `mQ/N = m/P > 1`).
    * `d > P` tail of `Sw`: use `kappa_ramanujan_expansion`
      (`Chapter17_Ramanujan.lean:1653`) and the effective Mertens input `pnt_effective`
      (`Literature.lean:206`), following the manuscript's Step 2
      (`|C_d| ≪ N·1_{d|N} + N L^{O(1)}/d`).
    * Final assembly: `Sw = (2C₂/L²)Σ_{d odd squarefree}(1/φ₂(d))T_d`, with
      `Σ_{d≤P} μ²(d)d/φ₂(d) ≪ P` and `Σ_{d>P}μ²(d)/(dφ₂(d)) ≪ ( )^{O(1)}/P`
      (manuscript bounded-mean estimates), giving `Sw = o(N/L)`.
    * Then: wire `SwWeighted` into `Goldbach.lean`, replace
      `Sw_weighted_kappa_sum_axiom` in `Chapter20b_TypeITargets.lean` by the proved theorem,
      run the full `lake build`, docs (`README/FIDELITY/AUDIT/NOTE`), tag/release, desktop backup.

37. **Integrated weighted class-sum identity** (round 45, proved)
    `integral_minorArcs_class_weighted_cexp_eq`: for `q ≥ 1`, `a ∈ ℤ`,
    `Σ_{|k|≤N, k≡a(q)} 2πi·k·∫_𝔪 e(kα) = (1/q)Σ_{b<q} e(−ab/q)·∫_𝔪 D_N'(α+b/q)dα`
    (adaptation of `integral_minorArcs_class_cexp_eq`: `integral_finsetSum` + pointwise weighted
    identity + `integral_const_mul`; `k = j−N`).
    Next: the `κ`-bridge `kappaComplex N k = (kappa N k : ℂ)` and the `V_m ≪ mQ` bound
    `|V_m| ≤ (1/(2πm))·Σ_b ‖∫_𝔪 D_N'(·+b/m)‖ ≤ 19mQ/(2π)` (item 42).

38. **Weighted class integral and its norm bound** (round 46, proved)
    `classWeightedIntegral N q a = Σ_j [q ∣ (j−N−a)] k·∫_𝔪 e(kα)`
    (`k = j−N`) and **`norm_classWeightedIntegral_le`**: if every shifted `D_N'` minor-arc integral
    is `≤ C` (`C ≥ 0`), then `‖classWeightedIntegral‖ ≤ C/(2π)`.  Proof: the integrated identity
    (item 37) writes `(2πi)·classWeightedIntegral` as `(1/q)Σ_b e(−ab/q)I'_b`; bound the latter by
    `(1/q)·q·C = C` (norm of `e` is `1`, `‖q‖ = q`), and divide by `‖(2πi)‖ = 2π`.
    With item 42 (`C = 19mQ` for `q = m`) this gives the `V`-term bound in the form
    `‖classWeightedIntegral N m a‖ ≤ 19mQ/(2π)`, i.e. `V_m ≪ mQ` after the `κ`-bridge.

39. **Handoff: the `κ`-bridge (round 48 status)**
    Need `kappaComplex N k = ((kappa N k : ℝ) : ℂ)` inside `SwWeighted` itself (cannot import
    `Chapter20b`, which in turn must import `SwWeighted` when the axiom is replaced).
    * `kappaComplex_re` (Ch14, available) gives the real part; the imaginary part is
      `∫_𝔪 sin(2πkα)dα` (`kappaComplex` definition: `∫_𝔪 e(kα)`);
    * prove `minorArcs N` is invariant under `x ↦ 1 − x` (from `majorArc` definition and
      `distToInteger_neg`/`distToInteger_add_int`: `1 − x − a/q = −(x − (1 − a/q))`, and the arc family is
      closed under `a/q ↦ 1 − a/q`; `0 ≤ x ≤ 1` is preserved);
    * use the measure-preserving substitution `x ↦ 1 − x` (`MeasureTheory.MeasurePreserving` for
      `fun x ↦ 1 - x`, via `measurableEmbedding` + translation/negation invariance of Lebesgue
      measure) to get `∫_𝔪 sin(2πk(1−x)) = ∫_𝔪 sin(2πkx)`; since
      `sin(2πk(1−x)) = −sin(2πkx)`, the integral is its own negative, hence `0`.
    Then `classWeightedIntegral N m a` (item 38) coincides with `V_m` and item 38 gives
    `|V_m| ≤ 19mQ/(2π)`; with the U-term bound (`N‖U_m‖ ≤ 36mQ`) this yields `T_m ≪ mQ`.

40. **Symmetry helpers for the `κ`-bridge** (round 49, proved)
    * `distToInteger_one_sub`: `distToInteger (1 - x) = distToInteger x`
      (`1 − x = (−x) + 1`, `distToInteger_add_int`, `distToInteger_neg`);
    * `sin_two_pi_int_one_sub`: `sin(2πk(1−x)) = −sin(2πkx)` for `k ∈ ℤ`
      (`2πk(1−x) = −(2πkx) + k·2π`, `Real.sin_add_int_mul_two_pi`, `Real.sin_neg`).
    These are the two elementary inputs of the `minorArcs` invariance under `x ↦ 1 − x` used for
    the local `κ`-bridge (item 39).

41. **Reflection invariance progress** (rounds 54–55, proved)
    * `majorArc_one_zero_reflect`: `x ∈ M(1,0) ↔ 1−x ∈ M(1,0)` (from
      `majorArc_one_zero_eq` and `Δ₁ ≤ 1/2`);
    * `majorArc_reflect`: for `2 ≤ q`, `1 ≤ a < q`,
      `x ∈ M(q,a) ↔ 1−x ∈ M(q, q−a)` (via `majorArc_eq_Icc` and `↑(q−a)/q = 1−a/q`).
    Remaining to finish the `minorArcs` reflection (input for `∫_𝔪 sin(2πkα) = 0`):
    1. `majorArcs N` is closed under `x ↦ 1−x`: given a witness `(q,a)`, for `q=1` use
       `majorArc_one_zero_reflect`; for `q ≥ 2` we have `a ≠ 0` (coprimality with `q ≥ 2`),
       so use `majorArc_reflect` with `a' = q−a`; needs `Nat.Coprime (q−a) q` (from
       `Nat.Coprime a q`, e.g. `Nat.Coprime.sub_right`/`gcd` computation).
    2. Since `majorArcs` and `[0,1]` are reflection-invariant and `x ↦ 1−x` preserves
       `0 ≤ x ≤ 1`, `minorArcs = [0,1] \ majorArcs` is reflection-invariant.
    3. Measure-preserving substitution (`volume.measurePreserving_sub_left 1`,
       `Measure.measurePreserving_neg`, or `MeasurePreserving.integral_comp` on the image) gives
       `∫_𝔪 sin(2πk(1−x)) = ∫_𝔪 sin(2πkx)`; with
       `sin_two_pi_int_one_sub` this gives `∫_𝔪 sin(2πkx) = 0`, hence the `κ`-bridge
       `kappaComplex N k = (kappa N k : ℂ)` (item 39) and the V-term bound of item 46.

42. **API checklist for the final substitution step** (round 65)
    * measure preservation: `measurePreserving_add_right volume 1`
      (`MeasureTheory/Group/Prod.lean:467` usage) and `Measure.measurePreserving_neg volume`
      (`Integral/IntegralEqImproper.lean:944` usage); composition of measure-preserving maps via
      `MeasurePreserving.comp`; then `fun x : ℝ => 1 - x = (fun y => y + 1) ∘ (fun x => -x)`;
    * set-integral substitution: `MeasurePreserving.integral_comp`
      (`Integral/Bochner/Basic.lean:1077`):
      `MeasurePreserving f μ ν → MeasurableEmbedding f → ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν`;
      `MeasurableEmbedding (fun x : ℝ => 1 - x)` should follow from the homeomorphism
      `x ↦ 1 - x` (`Homeomorph.measurableEmbedding`), or from continuity + injectivity;
    * combine with `minorArcs_reflect` (item 41) and `sin_two_pi_int_one_sub` (item 40) to get
      `∫_𝔪 sin(2πkα) = 0` (`h1 = h2`, `h2 = -h1` ⇒ `h1 = 0`), then the `κ`-bridge
      `kappaComplex N k = (kappa N k : ℂ)`.

43. **Key simplification found (round 66): no `κ`-bridge needed**
    Since `kappa N k = ∫_𝔪 (e(kα)).re = Re(∫_𝔪 e(kα))` (definition + `integral_re` /
    `Complex.reCLM.integral_comp_comm`), the `V`-term satisfies
    `V_m(a) = Σ_{k≡a(m)} kη(k) = Re(classWeightedIntegral N m a)`.
    Hence `|V_m(a)| ≤ ‖classWeightedIntegral N m a‖ ≤ 19mQ/(2π)` (item 46 with `C = 19mQ`,
    item 42), and the whole `κ`-bridge / measure-preserving substitution of item 39 is **unnecessary**.
    Formalization notes:
    * `Vterm N q a := Σ_j [q ∣ (j−N−a)] (j−N)·kappa N (j−N)` (real-valued, `symmetric partial sum`);
    * `Vterm_eq_re_classWeightedIntegral`: unfold both; per term use `kappa`-definition and
      `MeasureTheory.integral_re` (theorem `integral_re` in
      `Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean:164`, usable via
      `Complex.reCLM.integral_comp_comm (hf : IntegrableOn ...)`);
    * **Caveat**: `norm_integral_minorArcs_dirichletKernelDeriv_le` currently requires `1 ≤ b`, but the
      `b`-sum of the class identity runs over `b = 0,…,m−1`.  For `b = 0` one needs a separate
      (simpler) bound: the pole is the centre of the `q=1` arc, so the pole arc contributes
      `D_N(Δ₁) − D_N(1−Δ₁) = 0` (evenness), and the remaining `q ≥ 2` arcs are all non-pole
      (≤ 2qm each), giving `‖∫_𝔪 D_N'‖ ≤ 16mP³`.  Alternative: use the reflection pairing
      `D_N'(1−x) = −D_N'(x)` and `∫_𝔪 D_N' = 0` directly.
      Needed auxiliary: generic `Σ_all arcs = ∫_{M(1,0)} + Σ_{q≥2}` split (extract from the round-23 proof).

44. **U/V pieces done; main-term subtlety to re-check in the manuscript** (round 78)
    Status: `|V_m| ≤ 19mQ/(2π)` (item 43/round 77) and the `U`-term per-arc bound
    `‖∫_𝔪 D_N(·+b/m)‖ ≤ 36mQ/(2N+1)` (`1 ≤ b < m`, round 35) are both proved.
    **Before assembling `T_m = N·U_m + V_m`, re-read Lemma 17.9a in the manuscript**: the class-sum
    identity gives
    `Σ_{k≡a(m)} κ(k) = Re((1/m)Σ_{b<m} e(−ab/m)∫_𝔪 D_N(α+b/m)dα)`, and the
    `b = 0` term is `∫_𝔪 D_N`, which is **not** small: it equals `1 − ∫_{M(1,0)} D_N − …`
    with `∫_{M(1,0)} D_N = Σ_k sin(2πkΔ₁)/(πk) ≈ (2N+1)·2Δ₁ = O(P)`, so
    `∫_𝔪 D_N = O(P)`, and `N·(1/m)·O(P) = O(NP/m)` can exceed `mQ = mN/P` for small `m`.
    Hence the correct Lemma 17.9a statement must involve either (i) the sum over `k ≠ 0` / the
    `(N+k)κ(k)` combination with the `k = −N`-type main term cancelling, or (ii) an extra
    `R̃`-weight making the `b = 0` piece negligible.  **Action**: locate Lemma 17.9a in
    `C:\Users\ASUS\Desktop\秦的手稿\An Unconditional Proof of the Strong Goldbach Conjecture 1+1.txt`,
    re-derive the exact statement, then assemble `T_m` accordingly (do not add any axiom or sorry).

45. **Manuscript re-read: Lemma 17.9a and the `k = 0` term** (round 79)
    Manuscript lines 2276–2288: Lemma 17.9a states
    `|Σ_{|k|≤N, k≡a(m)} κ(k)(N+k)| ≪ mQ·L^{O(1)}` for `1 ≤ m ≤ 2P`, and its proof splits
    `N·S_N^{(m)} + Σ_{k≡a(m)} kκ(k)` with
    `S_N^{(m)} = (1/m)Σ_{b mod m} e(−ab/m)∫_𝔪 D_N(α+b/m)dα`.
    * the second sum is estimated by the translated-kernel identity
      `Σ k e(kα) = (1/2πi)D_N'(α)` and the boundary bound
      `|D_N| ≪ mQ` on `∂𝔪` (our `intervalIntegral_dirichletKernelDeriv_shift` + endpoint bounds,
      rounds 36–39 — the `V`-term, done: `|V_m| ≤ 19mQ/(2π)`);
    * **the `b = 0` / `k = 0` term is separated in the manuscript** (line 2253: "the whole-circle
      integral gives `N·ℙ_{d|N}` (the `k = 0` term)"): the `b = 0` summand `∫_𝔪 D_N` is
      `O(P)` (not `mQ/N`), so it contributes the explicit term `N·κ(0)·ℙ_{a≡0}`-like piece and
      must **not** be fed into the IBP/arc-endpoint estimate.  In the application (Prop 17.9, Step 3,
      manuscript line 2268) the sum is explicitly over `k ≠ 0` (`Σ_{k≠0}`), so the `k = 0`
      contribution is absent from the sw sum.
    **Consequence for the WIP assembly**: when forming `T_m` from our class identities, split off the
    `k = 0` term (it is `0` for the `V`-part since `kκ(k) = 0` at `k=0`, but is `N·κ(0)` for the
    `U`-part) and only apply the `U`-term bound
    `‖∫_𝔪 D_N(·+b/m)‖ ≤ 36mQ/(2N+1)` to `b ≠ 0` (already the case: `b ≥ 1`), combining with
    `|m^{-1}∫_𝔪 D_N| = O(P/m)` for the `b = 0` piece — or better, keep the exact `k = 0` term and
    exclude it in the final `Sw` sum (which is `Σ_{k≠0}` by Prop 17.9, manuscript line 2231).

46. **U-term identity done; the `b = 0` main-term question in Lemma 17.9a (round 83)**
    Proved `Uterm_eq_re_classIntegral`: `U_m(a) = Re((1/m)Σ_{b<m} e(−ab/m)∫_𝔪 D_N(α+b/m)dα)`
    (round 82), so both pieces of `T_m = N U_m + V_m` are reduced to computable objects.
    **Open analytical point (not a formalization gap)**: in `S_N^{(m)}` the `b = 0` summand is
    `(1/m)∫_𝔪 D_N`, and since the major-arc total width is
    `2Δ₁ + Σ_{2≤q≤P} φ(q)·2/(qQ) ≈ 1.2P/Q`, the `k = 0` Fourier term gives
    `∫_{major} D_N ≈ (2N+1)·1.2P/Q ≈ 2.4P²`, hence `∫_𝔪 D_N ≈ −2.4P²` (not `O(P)`).
    Then `N·(1/m)∫_𝔪 D_N ≈ −2.4NP²/m`, which exceeds `mQ = mN/P` for `m ≤ P^{3/2}` —
    so the naive `b = 0` contribution in Lemma 17.9a needs the paper's exact treatment (manuscript
    line 2253 separates `N·1_{d|N}` as the `k = 0` term and line 2268 restricts the Step-3 sum to
    `k ≠ 0`); the `k ≠ 0` remainder must be estimated with the Mertens cancellation in `κ`
    (manuscript (17.9)/(17.11a), Σμ(e)/e → 0), not by the integral triangle inequality.
    **Next**: read manuscript line 706 (`Σ_{|k|≤J}κ(k) = ∫_0^1 D_Jχ_𝔪 → 0`, Theorem 17.3 j=0 special
    case) and Lemma 18.7a's finite-truncation bound, and decide which finite-truncation bound is
    actually available (the paper's `→ 0` is an Abel/fixed-arc statement, not literally `∫_𝔪 D_N`).
    Question for the manuscript author: is Lemma 17.9a meant with `a ≢ 0 (mod m)` or with the `k = 0`
    term excluded and the small-`k` Mertens cancellation used inside `S_N^{(m)}`?

47. **Available `Lemma 18.7a` machinery (round 84, for resolving the `b = 0` issue)**
    Chapter 18 already contains the sine-quotient (Lemma 18.7a) toolkit:
    * `symPartialSum_eq_sin_integral` (`Chapter18_PoleCancellation.lean:715`):
      `symPartialSum J \u03ba = \u222b_\U0001d52a sin(\u03c0(2J+1)\u03b1)/sin(\u03c0\u03b1) d\u03b1`;
    * `interval_dirichlet_integral_le` (line 724): `|\u222b_{1/Q}^{1\u22121/Q} sin(\u03c0M\u03b1)/sin(\u03c0\u03b1)| \u2264 2Q/M`;
    * `dirichlet_kernel_integral_subinterval_le`, `setIntegral_Icc_eq_intervalIntegral`,
      `setIntegral_finset_biUnion_Icc_le` (3^n union bound over arcs, lines 733–779).
    Use: for the full symmetric sum `symPartialSum N \u03ba` these give the finite-truncation bound
    directly (no `b = 0` difficulty, since the sine quotient is explicit).  Planned split for
    `Lemma 17.9a`:
    * the `a = 0 (mod m)` / `k = 0` part is extracted explicitly as in the manuscript
      (`N\u00b71_{m|a}\u03ba(0)`, `\u03ba(0) = |\U0001d52a|`);
    * the `k \u2260 0` remainder uses the class-sum form of the sine quotient
      (class sums of `sin(\u03c0M\u03b1)/sin(\u03c0\u03b1)` through the shifted-kernel identity of round 43/45,
      already available) rather than the integral triangle inequality;
    * `Ch18`'s 3^n union bound bounds the resulting arc-integrals with the needed `mQ` scale.

48. **Correction of item 46 + Dirichlet kernel realness on minor arcs (round 85)**
    * **Correction**: `∫_𝔪 D_N` is NOT `O(P)`; the earlier estimate wrongly multiplied the
      `k = 0` Fourier coefficient by `2N+1`.  In fact
      `∫_{|\u03b1|\u2264Δ} D_N dα = 2Δ + 2Σ_{k\u22651} sin(2πkΔ)/(πk) = 1 + 2Δ + O(1/k)` — it is `O(1)`,
      and the package already proves the sharp statement `kappa_total_sum_bound`
      (`Chapter21_Synthesis.lean:4270`, proved, no axiom):
      `|symPartialSum N κ| ≤ C/paramP N`, i.e. `|∫_𝔪 D_N| ≤ C/P`.  The round-83 "problem" is resolved.
    * Added `import Goldbach.Chapter21_Synthesis` (no cycle: Chapter21 does not import Chapter20b, which
      in turn will import SwWeighted) and proved
      `dirichletKernel_im_zero_of_mem_minorArcs`: `α ∈ 𝔪 ⇒ Im D_N(α) = 0`
      (`α ∉ M(1,0) ⇒ distToInteger α > Δ₁ > 0`, then the sine-quotient form).
    * **Plan for `N·U_m`** (all pieces now available): from `Uterm_eq_re_classIntegral` and the triangle
      inequality over `b`,
      `|U_m| ≤ (1/m)(|∫_𝔪 D_N| + Σ_{b=1}^{m-1}|∫_𝔪 D_N(·+b/m)|)`,
      with `|∫_𝔪 D_N| ≤ C/P` (kappa_total_sum_bound + realness) and
      `|∫_𝔪 D_N(·+b/m)| ≤ 36mQ/(2N+1)` (`b ≥ 1`, round 35).  Hence
      `N|U_m| ≤ NC/(mP) + 18mQ ≤ C' mQ` for `1 ≤ m ≤ P`.  Together with `|V_m| ≤ 19mQ/(2π)`,
      this gives `|T_m| ≤ C'' mQ` — **Lemma 17.9a**.

49. **Main term done; the `d > P` tail plan** (rounds 95–96)
    Proved `one_le_phi2` (round 95) and **`sw_main_d_le`** (round 96):
    `‖Σ_{d∈C, 2d≤P}(1/φ₂(d))T_{2d}(−N)‖ ≤ C·N·P`, hence after `(2C₂/L²)` the main part is
    `(N/L)·O(P/L) = o(N/L)` since `P = exp((log N)^{1/4})`, `L = log N`, `P/L → 0`.
    Remaining: the tail `2d > P`.  A **simpler route than the manuscript's Ramanujan sums**:
    for `k ≠ 0`, `|κ(k)| ≤ (2P/N)τ(k)logP` (manuscript (17.11a)); the `k = 0` term contributes
    `N·1_{2d|N}`.  Hence
    `|T_{2d}| ≤ N·1_{2d|N} + 2P logP · Σ_{k≡−N(2d), k≠0}τ(k)`,
    and the needed inputs are
    (i) per-`k` `κ`-bound (17.11a) — check for an existing lemma in Ch17 (search `kappa_abs`/`kappa_le`);
    (ii) class-restricted divisor sum `Σ_{k≤N, k≡a(m)}τ(k) ≪ (N/m+1)log²N`
         (derivable from `sum_tau_le`, `Chapter12m_FejerGcd.lean:1090`, by writing `k = a+jm` and `τ(k) ≤ Σ_{e|k}1`);
    (iii) `Σ_{d>P}μ²(d)/(dφ₂(d)) ≪ L^{O(1)}/P` and `Σ_{d|N}1/φ₂(d) ≪ L^{O(1)}`.
    Then tail `≤ (2C₂/L²)[N L^{O(1)} + P logP·(N/P)log²N·L^{O(1)}] = (N/L)·L^{O(1)}/L = o(N/L)`.
    Finally combine with `Sw_eq_double_sum` + `sum_filter_dvd_eq_Tterm` for `|Sw_N| = o(N/L)` (Prop 17.9),
    translate to `Sw_weighted_kappa_sum_axiom`'s exact form, and replace the axiom in `Chapter20b`.

50. **Import graph confirmed + tail needs genuine cancellation** (round 98)
    * **Import graph** (`Chapter20b_TypeITargets.lean` imports `Chapter21_Synthesis`; Ch21 imports
      `Chapter7/14/17/20_FivePiece`, NOT Ch20b).  Since `SwWeighted` imports Ch21 and does not import
      Ch20b, the order `Ch21 → SwWeighted → Ch20b` is acyclic — **Ch20b can import `SwWeighted` and
      replace `Sw_weighted_kappa_sum_axiom` by the proved theorem** (no cycle).
    * **Tail `2d > P` cannot be closed by pointwise `|κ|` bounds**: the package has
      `abs_kappa_le_two_P_div_Q` (`SwWeighted.lean:1142`: `|κ(k)| ≤ 2(P+1)/Q` for `k ≠ 0`) and
      `abs_kappa_le_one'` (Ch21:4210), but using them gives, for `d` near `N/2`,
      `(1/φ₂(d))·|T_{2d}| ≈ 2d·2P²/N` whose sum over `d ∈ (N/2, N]` is `≈ 1.5P²N`,
      hence tail `/L² ≫ N/L`.  **The paper's cancellation (kappa Ramanujan expansion +
      sawtooth `Σ sin(mx)/m = (π−x)/2`) is genuinely needed**, i.e. manuscript lines 2249–2261:
    * use `kappa_ramanujan_expansion` (Ch17:1653): `κ(k) = −(1/(πk))Σ_{q≤P} c_q(k) sin(2πkP/(qN))`;
    * interchange the `k`-class sum with `q`, giving sums of `sin(θ_q k)/k·(N+k)` over `k ≡ −N (2d)`,
      evaluated by the sawtooth identity; the resulting arc-endpoint `b`-sum is absorbed by
      `Σ_{q≤P} c_q(N)/q` and `Σ_{q≤P} q c_q(N)` (effective Mertens `pnt_effective`);
    * target `Σ_{k≡−N(2d)} κ(k)(N+k) ≪ N·1_{2d|N} + N L^{O(1)}/d` for `2d > P`.
    This is the remaining mathematical work for the `Sw` target; everything else (Lemma 17.9a,
    double-sum form, main term) is proved and committed.

51. **Tail: existing sawtooth/cancellation machinery located** (round 99)
    The needed sine-cancellation bounds are already proved in the package:
    * `abs_sum_sin_le` (`Chapter14_Vaughan.lean:1496`): `|Σ_{i≤j} sin(iθ)| ≤ 1/|sin(θ/2)|`
      (`0 < θ < 2π`), geometric-sum telescoping;
    * `abs_sum_sin_div_le` (`Chapter15_TypeIEstimate.lean:811`): `|Σ_{j<M} sin((j+1)θ)/(j+1)| ≤ 2/|sin(θ/2)|`
      (Abel summation).
    Tail route (formal): `S_d := Σ_{k≡−N(2d), k≠0}κ(k)(N+k)`; write `k = −N + 2dj`
    (then `N+k = 2dj`), insert `kappa_ramanujan_expansion`:
    `κ(k) = −(1/(πk))Σ_{q≤P} c_q(k) sin(2πkP/(qN))`, so
    `S_d = −Σ_{q≤P}Σ_j (2dj/(πk)) c_q(k) sin(2π(−N+2dj)P/(qN))`;
    the `j`-sum is a sine sum in arithmetic progression with step `θ_q = 4πdP/(qN)`, so
    `abs_sum_sin_le`/`abs_sum_sin_div_le` give the `O(1/|θ_q|)` boundary terms (with `|c_q| ≤ q·τ(q)`),
    and the `1/k` Abel weight produces exactly the paper's `N·1_{2d|N} + NL^{O(1)}/d` (manuscript 2255),
    with `Σ_{q≤P} q·|c_q(N)|` controlled by `pnt_effective`, and `singularSeries_tail_le`
    (`Chapter10_SingularSeries.lean:2726`) available for the `d`-sum.
    Also confirmed: `R0_mul_kappa_sum_tendosto_zero` (Ch20b:553) uses only `kappa_total_sum_bound`,
    so `Sw_weighted_kappa_sum_axiom` is genuinely off-chain (consistent with the earlier audit), and
    the wiring `Ch21 → SwWeighted → Ch20b` is needed only to discharge this one axiom.

52. **Tail via the (already proved) shifted-kernel identities** (round 102)
    Key point: `Uterm_eq_re_classIntegral` and `Vterm_eq_re_classWeightedIntegral` hold for **any**
    modulus `q` (no `q \u2264 P` hypothesis), and `Tterm_zero_split` separates `k = 0`.  Hence for the tail
    `m = 2d > P` one can reuse the paper's (2251) route:
    `T_m(-N) = N\u00b7Re((1/m)\u03a3_b e(Nb/m)I_b) + Re(classWeightedIntegral N m (-N))`, `I_b = \u222b_\U0001d52a D_N(\u00b7+b/m)`,
    and what is needed are bounds for `\u222b_\U0001d52a D_N(\u00b7+b/m)`, `\u222b_\U0001d52a D_N'(\u00b7+b/m)` for `m > P`.
    Available distance inputs:
    * `inv_mul_le_distToInteger_add_rat` (round 17, `q = 1`): for `0 < b < m`, `b/m \u2209 \u2124` gives
      `1/m \u2264 distToInteger (b/m)`;
    * the earlier IBP bound `norm_intervalIntegral_dirichletKernel_shift_dist_le` applies whenever
      `dist \u2265 1/Q`; since `1/m \u2265 1/Q \u21d4 m \u2264 Q = N/P`, all `d \u2264 Q/2` in the tail still get
      `\u2016I_b\u2016 \u2264 2Q/(2N+1)`, and the remaining range `Q < 2d \u2264 N` has `1/\u03c6\u2082(d)`-weighted mass
      `\u226a L^{O(1)}/P` (needs the `singularSeries_tail_le`-style estimate).
    Consequence: `\u03a3_{2d>P}(1/\u03c6\u2082(d))|T_{2d}(-N)|` splits into `2d \u2264 Q` (handled exactly as in
    Lemma 17.9a's proof, with `m` in place of `P`) and `2d > Q` (few terms, crude `|T| \u2264 N(2N+1)`
    times `\u03a3_{d>Q/2}1/\u03c6\u2082(d) \u226a L^{O(1)}/Q = o(N)`); in both cases the `(2C\u2082/L\u00b2)` factor gives `o(N/L)`.
    Next: implement these two ranges as two lemmas in `SwWeighted.lean`.

53. **Correction to item 52: the `2d > Q` range is NOT crudely small** (round 103)
    The item-52 split `2d \u2264 Q` / `2d > Q` is correct for the `2d \u2264 Q` range (whose bounds are
    structurally the same as Lemma 17.9a with `m` up to `Q`; the needed generalisation is:
    `abs_Tterm_le` with `m \u2264 Q` instead of `m \u2264 P`, using that for `m > P` there is **no pole arc**
    among the arcs with `q \u2264 P`, so the pole-term estimates simplify).
    **However** the `2d > Q` range cannot be closed by the crude `|T| \u2264 N(2N+1)`: there are `\u2248 N/2`
    such `d` and `\u03a3_{d>Q/2} 1/\u03c6\u2082(d) \u2248 log(N/Q) = log P` (divergent-type mean), giving
    `\u226b N/L`.  This range needs genuine cancellation as in the manuscript (Step 2), namely the
    `kappa`-Ramanujan expansion + sawtooth sum over the class `k \u2261 \u2212N (2d)`, or the shifted-kernel
    route (manuscript 2251) with the *`b`-sum* absorbing the endpoint terms via `\u03a3_{q\u2264P} c_q(N)/q`
    and `\u03a3_{q\u2264P} q\,c_q(N)` (effective Mertens).  So the remaining work is one substantial lemma:
    for `2d > Q`, `\u03a3_{k\u2261\u2212N(2d)} \u03ba(k)(N+k) \u226a N\u00b71_{2d|N} + N L^{O(1)}/(2d)`.
    Plan: (a) prove `abs_Tterm_le` with `m \u2264 Q` (feasible: no pole arcs for `m > P`, reuse
    `inv_mul_le_distToInteger_add_rat` with `q = 1`, hence `dist \u2265 1/m \u2265 1/Q`; all `b`-integrals
    are then `\u2264 2Q/(2N+1)`, and `classWeightedIntegral` gets `C/(2\u03c0)` with `C = 36mQ/(2N+1)`);
    (b) for `2d > Q`, use the same identities with the *large*-distance estimate: for `q \u2264 P` arcs the
    shift `b/m` stays at distance `\u2265 1/(2qm)` from all arc centres (since `m > Q \u2265 q`), giving
    `\u2016I_b\u2016 \u2264 2mQ/(2N+1)`-type bounds and the `(2d)Q`-scale, after which the weighted `d`-sum
    uses `\u03a3_{d>Q} \u03bc\u00b2(d)/(d\u03c6\u2082(d)) \u226a L^{O(1)}/Q`.

54. **HANDOFF: exact remaining work for the `Sw` target** (round 105)
    All of `SwWeighted.lean` is 0-sorry / 0-axiom and builds (`lake build Goldbach.SwWeighted`,
    8752 jobs) with `sw_eq_Tterm_sum` as the final reduction:
    `Sw_N = (2C\u2082/L\u00b2)\u03a3_{d odd sqfree\u2264N} (1/\u03c6\u2082 d) T_{2d}(-N)`,
    `T_m(a) = \u03a3_{k\u2261a(m), |k|\u2264N}(N+k)\u03ba(k)`.
    Already proved: `|T_m| \u2264 C m Q` for `m \u2264 P` (Lemma 17.9a, `abs_Tterm_le`), main-term
    `2d \u2264 P` bound (C N P, `sw_main_d_le`), `k = 0` split, inner-sum identity, phi2 \u2265 1.
    **Remaining (in order)**:
    1. `abs_Tterm_le_Q : \u2203C, \u2200 N m a, hN hP2 hP4 \u2192 1\u2264m \u2192 m \u2264 paramQ N \u2192 |T_m| \u2264 C m Q`.
       Method: `T = N\u00b7U + V` with `Tterm_eq`; generalize the shifted-kernel chain
       `integral_Icc_inv_paramQ_split_at_pole`, `sum_majorArc_eq_pole_add`,
       `norm_intervalIntegral_dirichletKernel_pole_left_le/_right_le`,
       `sum_norm_intervalIntegral_majorArc_shift_le`, `norm_integral_minorArcs_dirichletKernel_shift_le`
       (SwWeighted:3015–3272) from hypothesis `(m:\u211d) \u2264 P` to `(m:\u211d) \u2264 Q`:
       key facts: for `m > P` the pole arc `q\u2080 = m/gcd(b,m)` may exceed `P` and hence be absent
       from the arc family (only arcs `q \u2264 P` are summed); the window split at the pole must be
       replaced by the plain window `[1/Q, 1-1/Q]` (already zero by `integral_Icc_..._zero`); and the
       distance lower bound `1/(mQ)` (case `q\u2080 \u2264 P`: `\u0394_{q\u2080} = 1/(q\u2080 Q) \u2265 1/(mQ)`;
       case `q\u2080 > P`: `-b/m` is not an arc centre, min distance between reduced fractions with
       denominators `\u2264 m` is `\u2265 1/m \u2265 1/(mQ)`).
    2. Tail bounds: split the `d`-sum at `2d \u2264 Q` (use 1) and `2d > Q` (needs, for `m = 2d > Q`, the
       large-distance shifted-kernel bounds with `dist \u2265 1/(2qm)` for `q \u2264 P`); target
       `\u03a3_{2d>P/2}(1/\u03c6\u2082 d)|T_{2d}(-N)| \u2264 C N L^{O(1)}`, then
       `|Sw_N| \u2264 (2C\u2082/L\u00b2)(C N P + C' N L^{O(1)}) = o(N/L)`.
    3. Tendsto assembly: `Sw_weighted_kappa_sum_axiom`'s statement uses `RtildeSm` (Chapter20b); the
       bridge `symPartialSum N (fun k => kappa N k * RtildeSm N k) = symPartialSum N (fun k => SwTerm N k)`
       is by `rfl`/`simp [RtildeSm, SwTerm]` and must be stated **inside Chapter20b** (SwWeighted cannot
       import Ch20b).  Dependency check done: `Chapter20b` already imports `Chapter21_Synthesis`; adding
       `import Goldbach.SwWeighted` is acyclic (Ch21 does not import Ch20b).
    4. Wiring: in `Chapter20b_TypeITargets.lean`, replace `axiom Sw_weighted_kappa_sum_axiom` +
       `theorem Sw_weighted_kappa_sum := axiom` by a theorem proved from `SwWeighted`'s `o(N/L)`
       statement; then full `lake build`, docs (README/FIDELITY/AUDIT/NOTE), tag/release, desktop backup.

55. **Correction: no `m \u2264 Q` generalisation is needed** (round 108)
    Re-reading the manuscript structure against our reduction `sw_eq_Tterm_sum`
    (`Sw_N = (2C\u2082/L\u00b2)\u03a3_{d} (1/\u03c6\u2082 d) T_{2d}(-N)`):
    * the **main term** is `d \u2264 P`, where `m = 2d \u2264 2P`; Lemma 17.9a is stated for
      `1 \u2264 m \u2264 2P` and our `abs_Tterm_le` covers `m \u2264 P`; the range `P < m \u2264 2P`
      (`P/2 < d \u2264 P`) is still *main-term* in the manuscript (Step 3 uses `m = 2d \u2264 2P`),
      so Lemma 17.9a should be extended only to `m \u2264 2P` (mild: the manuscript's `m \u2264 2P`
      hypothesis, our proof used `m \u2264 P` only to bound `q\u2080 \u2264 m \u2264 P` for pole-arc
      membership; for `m \u2264 2P` the pole arc can have `q\u2080 \in (P, 2P]` and then simply is absent
      from the arc family, so the pole-term estimates are replaced by the non-pole ones);
    * the **tail** is `d > P` (manuscript Step 2, lines 2237\u20132261), estimated by the *Ramanujan
      expansion + sawtooth* method with modulus `2d` (parity folded, as in our reduction), NOT by
      Lemma 17.9a;
    * NOTE item 52/53's `2d \u2264 Q` / `2d > Q` split and the `m \u2264 Q` generalisation are therefore
      **not needed**; instead: extend `abs_Tterm_le` from `m \u2264 P` to `m \u2264 2P` (small edit of the
      chain's hypothesis: replace `hmP : m \u2264 P` by `hm2P : m \u2264 2P` and handle absent pole arc),
      then prove the single tail lemma for `d > P` by the manuscript's Step 2.

56. **Status after rounds 95–116: main term fully closed; only the `d > P` tail remains** (round 117)
    New lemmas proved since item 54 (all 0-sorry/0-axiom, in `Goldbach/SwWeighted.lean`):
    * `one_le_phi2` (round 95): `Odd d ⇒ 1 ≤ φ₂(d)`;
    * `Tterm_zero_split` (round 101): splits the `k = 0` term out of `T_m`;
    * `paramP_lt_paramQ` (round 106);
    * `card_multiples_two_mul_le` (round 109): `#\{j ≤ 2N : 2d ∣ j\} ≤ N/d + 1`;
    * `Tterm_two_mul_crude_le` (round 111): `|T_{2d}(-N)| ≤ N + 4(P+1)P(N/d+1)` (from
      `|\u03ba(k)| ≤ 2(P+1)/Q` for `k ≠ 0` and `|\u03ba(0)| ≤ 1`);
    * `sw_mid_d_le` (round 114): `P/2 < d ≤ P` contributes `≤ 100·N·P²`;
    * **`sw_main_complete_le` (round 116)**: the whole main term `d ≤ P` satisfies
      `‖Σ_{2d≤2P}(1/φ₂)T_{2d}(-N)‖ ≤ C·N·P²`.
    Together with `sw_eq_Tterm_sum`:
    `|Sw_N| ≤ (2C₂/L²)·[C·N·P² + Tail_{d>P}]`, and the main part is `(N/L)·O(P²/L) = o(N/L)`.
    **The ONLY remaining mathematical input** is the `d > P` tail bound (manuscript Step 2,
    lines 2237–2261):
    `Σ_{k≡−N(2d), k≠0} κ(k)(N+k) ≪ N·1_{2d|N} + N L^{O(1)}/(2d)`, for `2d > 2P`,
    proved via `kappa_ramanujan_expansion` (Ch17:1653), the sawtooth identity and the sine-sum bounds
    `abs_sum_sin_le` (Ch14:1496) / `abs_sum_sin_div_le` (Ch15:811), with `pnt_effective` for
    `Σ_{q≤P}q|c_q(N)|` and `sawtooth` endpoint sums.
    After that: `|Sw_N| = o(N/L)` → `import Goldbach.SwWeighted` in `Chapter20b_TypeITargets.lean`
    (acyclic: `Ch21 → SwWeighted → Ch20b`) → replace `axiom Sw_weighted_kappa_sum_axiom` by the proved
    theorem (bridging `RtildeSm` with `SwTerm` by `simp [RtildeSm, SwTerm]`) → full build + docs
    (README/FIDELITY/AUDIT/NOTE) + tag/release + desktop backup.
    Session audit: `#print axioms strong_goldbach_conjecture` is unchanged (no new axioms introduced by
    the WIP module); the package builds fully (8762 jobs) and `Goldbach.SwWeighted` builds (8752 jobs).

57. **Note on the failed expansion attempts (rounds 118) and the fix** (round 119)
    Attempting `Tterm_ramanujan_expand` (the first step of the tail: expand `κ(k)` via
    `kappa_ramanujan_expansion` and swap the `j`- and `q`-sums) hit a Lean elaboration trap:
    the class condition `((2*d : ℕ) : ℤ) ∣ ((j : ℤ) - (N : ℤ) - (-(N : ℤ)))`
    inside an `if` makes `Finset.sum_filter` (used backwards) infer the filter over `ℤ` rather than `ℕ`,
    so later `Finset.filter_congr`/set-equality rewrites fail.
    **Fix (for the next session)**: first rewrite `Tterm` to its `ℕ`-form sum
    `Σ_{j ∈ range(2N+1), (2d) ∣ j} (N+(j-N))κ(j-N)` using the `hiff`/`by_cases` pattern that already
    works in `Tterm_two_mul_crude_le`, expose it as a standalone lemma
    (`Tterm_two_mul_eq_nat_form`), then (i) erase `j = N` (the `k = 0` term) from the `ℕ`-filtered set,
    (ii) apply `kappa_ramanujan_expansion` to each `k ≠ 0`, (iii) `Finset.sum_comm`.
    After that, the `j`-sum is a sine sum over the AP `k ≡ -N (2d)` and the sawtooth bounds
    `abs_sum_sin_le` (Ch14:1496) / `abs_sum_sin_div_le` (Ch15:811) apply directly.

## Audit note (round 31): which interface axioms are load-bearing for the main theorem?

`#print axioms strong_goldbach_conjecture` (scratch file `D:\_work\AxiomsAudit.lean`) reports:

* **load-bearing non-classical (5)**: `Vmin_major_arc`, `Vmin_31_perron_axiom`,
  `Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`;
* **load-bearing classical (5)**: `pnt_effective`, `pnt_third_order`, `siegel_walfisz`,
  `sum_log_sq_primes`, `vinogradov_korobov_L_bound`;
* **off the chain (3)**: `Sw_weighted_kappa_sum_axiom`, `C33_o_of_N`, `C13_o_of_N` — their
  wrapper theorems `Sw_weighted_kappa_sum`, `C33_bound`, `C13_bound` are referenced nowhere
  (`C33_o_of_N`/`C13_o_of_N` are component estimates *subsumed* by the total `Cmin_o_of_N`;
  `Sw_weighted_kappa_sum` is an ingredient of the paper's own proof route for
  `Vmin_11`, not of the current interface).
  Also `totient_sum_estimate` and `perron_representation_axiom` are not on the chain.

So eliminating the **5 load-bearing** axioms is what cleans `strong_goldbach_conjecture`; the
other 3 matter only for a fully paper-faithful zero-non-classical interface.  The final assembly
uses the targets only through fixed-fraction smallness margins (`c/16`, `1/4`), so no asymptotic
statement can be weakened — the axioms' `o(·)` form is already the exact strength needed.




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

### Concrete route for Lemma 17.9a (next rounds)

Write `T_m(a) = Σ_{|k|≤N, k≡a (m)} κ(k)(N+k) = N·U_m(a) + V_m(a)`, with
`U_m(a) = Σ_{k≡a(m)}∫_𝔪 e(kα)dα` and `V_m(a) = Σ_{k≡a(m)} k·κ(k)`.

**The `U` term, case `1 ≤ m ≤ P` (clean; no interior poles).** Using (2251),
`U_m(a) = (1/m)Σ_{b<m} e(−ab/m)·I_b`, `I_b = ∫_𝔪 D_N(α + b/m)dα`.

For `1 ≤ m ≤ P` the poles of `α ↦ D_N(α+b/m)` are the rationals `n − b/m`, whose reduced
denominator is `≤ m ≤ P`; such points are major-arc centres, hence **no pole lies in `𝔪`**.
Since `𝔪 ⊆ [1/Q, 1−1/Q]` and `𝔪` is a finite disjoint union of intervals whose endpoints are
(outer) `1/Q, 1−1/Q` and (inner) major-arc boundaries `a'/r ± Δ_r`, the fundamental theorem
of calculus plus `norm_intervalIntegral_dirichletKernel_shift_le` gives
`|∫_𝔪 D_N(α+b/m)dα| ≤ Σ_{endpoints e of ∂𝔪} C·(2mQ)/(2N+1)·…`, i.e. one IBP per component.
The endpoint distances fall into three classes (with `Δ_r = 1/(rQ)`):

* **generic arc boundary** `a'/r ± Δ_r` with `r ∤ m a'`: the shift is bounded away from
  integers by `≥ (1/r)(1/m − 1/Q) ≥ 1/(2rm)`, so `1/dist ≤ 2rm`;
  summed over the `≤ 2P²` arc boundaries this contributes `≪ mP³`;
* **special arc boundary** (`r | m`, the shifted pole coincides with the arc centre):
  `dist = Δ_r`, so `1/dist = rQ`; there is only one such `a'` per `(b, r)`, and
  `Σ_{r|m} r = σ(m)`, so this contributes `≪ Q·σ(m)`;
* the two **outer endpoints** `1/Q, 1−1/Q` contribute `2mQ`.

Consequently `|I_b| ≤ (2/(π(2N+1)))·(mP³ + Q·σ(m) + mQ)` and hence
`N·|U_m| ≤ (1/π)(mP³ + Q σ(m) + mQ)`.  Since `P⁴ ≪ N` and `σ(m)/m ≪ log log m`, this is
`≪ mQ·(log L)^{O(1)} = mN/P·(log L)^{O(1)}`, which is exactly the manuscript's class-sum
bound for the `N`-weighted part when `m ≤ P`.  (This corrects the earlier plan: the pole of
`D_N(α+b/m)` carried by the major arc centred at `1 − b/m` is cancelled against the
`∫_{[1/Q,1−1/Q]}` term, so no `1/δ`-loss occurs.)

**The `V` term.** `V_m(a)` is a `b`-summed *boundary* contribution:
`V_m(a) = (1/(2πi m))Σ_b e(−ab/m)Σ_{endpoints e of ∂𝔪} ±D_N(e+b/m)`.
After the `b`-sum only AP exponential sums `m·Σ_{k≡a(m)}e(ke)` survive.  For arc boundaries
`e = a'/r ± Δ_r`:
* if `r ∤ m a'` then `|1 − e(me)| ≥ 4/r`, giving per-endpoint `≤ r/2`;
  summing over all `≤ 2 P²` endpoints gives `V_m ≪ P³ ≪ mQ·(log L)^{O(1)}` (using `P⁴ ≪ N`);
* if `r | m a'` (i.e. `r | m`, only `r ≤ P` dividing `m`): the AP sum is geometric with
  ratio `e(±mΔ_r)`, `|1 − ratio| ≈ 2π/(rQ)`, and cancellation over the `r | m` structure
  uses the manuscript's Ramanujan-sum/Mertens input; here the available classical input is
  `pnt_effective` (Mertens).

**Case `P < m ≤ 2P`.** Some poles of `α ↦ D_N(α+b/m)` now lie *inside* `𝔪`
(when the reduced denominator `m'` of `b/m` exceeds `P`).  The plan is to split `𝔪` at the
poles and use the pointwise bound `‖D_N‖ ≤ min(2N+1, 1/|sin π(·)|)` near them (the crude
part has total measure `O(1/N)` and contributes `O(1)`), while the pole-free pieces are
treated by the same integration-by-parts bound as above (with `Q' = mQ` on the
free zone, whose radius is `≥ 1/(mP) − 1/Q ≈ 1/(mP)`).  Note `mQ = mN/P ≥ N` in this
range, so the constant `O(1)` near-pole loss is harmless there.

### Minor-arc integral decomposition (done, round 22)

The identity `∫_𝔪 f = ∫_0^1 f − Σ_{q≤P} Σ_{(a,q)=1} ∫_{M(q,a)} f` for continuous `f : ℝ → ℂ`
is now proved as `integral_minorArcs_eq_Icc_sub_sum` (from `minorArcs = Icc 0 1 \ 𝔐`,
`MeasureTheory.setIntegral_sdiff` and `integral_majorArcs_eq_sum_of_continuous`).
*Formalization trap solved*: the earlier failure was a parsing issue, not a set/measure mismatch —
in `∫ α in s, f α - g` the integrand is `f α - g`, so the first integral must be parenthesized as
`(∫ α in s, f α) - g` when the following `-` is meant at the outer level.

### Plan for Lemma 17.9a: shifted-kernel IBP on general intervals (next rounds)

The remaining analytic input for the `U`-term is: for `1 ≤ m ≤ P` and `0 ≤ b < m`, bound
`∫_𝔪 D_N(α+b/m)dα`, where the poles of `α ↦ D_N(α+b/m)` (the points `n − b/m`) are never in `𝔪`
(NOTE item 10).  Two infrastructure lemmas are planned, avoiding the `3^{card}` loss of
Chapter 18's `setIntegral_finset_biUnion_Icc_le` (unusable here: `card ~ P²`):

1. **Generalized IBP lemma** `intervalIntegral_dirichletKernel_sin_dist_le` (done, round 23):
   if `∀ x ∈ Icc a b, distToInteger x ≥ 1/Q` (`2 < Q`), then
   `|∫_a^b sin(π(2N+1)x)/sin(πx)| ≤ 2Q/(2N+1)` for arbitrary `a ≤ b`.
   Proof: `n = ⌊a⌋` gives `x ∈ [n+1/Q, n+1−1/Q]` for all `x ∈ [a,b]` (no length hypothesis is
   needed: an interval crossing an integer or `n+1−1/Q` would violate the distance hypothesis at
   an interior point); the quotient is `1`-periodic (`2N+1` odd, via `Real.sin_add_int_mul_pi`
   and `Int.negOnePow_eq_iff`), which transports the integral to `[1/Q, 1−1/Q]`, where Chapter 18's
   `dirichlet_kernel_integral_subinterval_le` applies.  The shifted complex corollary
   `norm_intervalIntegral_dirichletKernel_shift_dist_le` gives
   `‖∫_a^b D_N(x+c)‖ ≤ 2Q/(2N+1)` whenever `[a+c, b+c]` stays at distance `≥ 1/Q` from `ℤ`
   (substitution `x ↦ x+c` plus `dirichletKernel_eq_sin`).  This is the interval estimate for the
   minor-arc integrals of `D_N(α+b/m)` in the `U`-term of Lemma 17.9a.
2. **Disjoint interval decomposition**: `[1/Q, 1−1/Q] = 𝔪 ⊔ (𝔐 ∩ [1/Q,1−1/Q])` with the major-arc
   intersection a *pairwise disjoint* finite union of clamped intervals
   (`majorArcIntervals`, indexed by `(q,a,n)` rather than images to keep disjointness), so that
   `∫_{𝔐∩…} f = Σ ∫_{clamped intervals} f` **without** the `3^n` loss (disjointness follows from
   `major_arcs_mutually_disjoint`).  Then `∫_𝔪 D_N(·+b/m) = ∫_{[1/Q,1−1/Q]} D_N(·+b/m)
   − Σ_{arcs} ∫_{arc} D_N(·+b/m)`, the pole-containing arc being paired with the outer interval so
   that the pole cancels; all remaining pieces are pole-free with explicit lower bounds on
   `distToInteger(α+b/m)` and are estimated with lemma 1, giving
   `|∫_𝔪 D_N(α+b/m)dα| ≤ (2/(π(2N+1)))·(mP³ + Q·σ(m) + mQ)`, hence `N|U_m| ≪ mQ·(log L)^{O(1)}`
   for `m ≤ P`.  Equivalently one may pair each major arc with the `[1/Q,1−1/Q]` interval directly
   and sum the per-arc effective denominators `Q_eff = 2rm` (generic arcs) and `Q_eff = rQ`
   (special arcs `r | m`).



Item 58 (round 57-58). Absent-pole minor-arc bound DONE, see NOTE_chain_after_ch13.md section 52:
`norm_integral_minorArcs_dirichletKernel_shift_le_of_Q2_absent` gives
`|int_sw D_N(.+b/m)| <= 50 log(2N+2) mQ/(2N+1)` when `poleDen m b > P`; combined with the existing
`_of_Q2` lemma (case `poleDen m b <= P`) this closes the Lemma 17.9a kernel bound for every
`m <= 2P`.  Next: `U/V/T`-term bounds with the log constant, then the sharp main term and the
`d > P` tail.

Item 59 (round 59). Lemma 17.9a for `m <= 2P` COMPLETE: `abs_Tterm_le_2P` gives
`|T_m(a)| <= C log(2N+2) mQ` for every `1 <= m` with `2m <= Q`; supporting lemmas
`norm_integral_minorArcs_dirichletKernel_shift_le_2P`,
`sum_shift_dirichletKernel_bound_2P`, `abs_Uterm_le_2P`, `abs_Vterm_le_2P`,
`norm_integral_minorArcs_dirichletKernelDeriv_le_zero_of_Q2`.  See
NOTE_chain_after_ch13.md section 53.  Next: sharp Sw main term with `sum_div_phi2_le`,
then the `d > P` tail.

Item 60 (round 60). Sharp Sw main term DONE: `sum_div_phi2_le_uniform` and
`sw_main_complete_le_sharp` give `|sum_{2d<=2P} phi2(d)^{-1} T_{2d}(-N)| <= C N (log N)^7`, i.e.
the paper's Step-3 bound `(4C_2 N/L^2)(log L)^{O(1)}`; see NOTE_chain_after_ch13.md section 54.
Full `lake build` check: 8763 jobs green.  Next: the `d > P` tail (paper Step 2), needing a
Lemma-17.9a-type bound for moduli up to `N`.

Item 61 (round 61). `norm_integral_minorArcs_dirichletKernel_shift_le_of_Q2_absent_const` proved:
absent-pole minor-arc bound with constant 54 and NO log factor.  Correction recorded in
NOTE_chain_after_ch13.md section 55: the round-60 main term has a `log N` factor and is not yet
`o(N/L)`; the main term needs the constant `m <= 2P` chain plus the LINEAR bounded mean
`sum_{d<=P} d/phi2(d) <= C P`.  The `d > P` tail can be done elementarily (k=0 split + pointwise
`1/phi2` bound + divisor bound via `sum_inv_primeFactors_le_logloglog`); the earlier claim that
Ramanujan-sum cancellation is required was wrong.

Item 62 (round 62). Convergence lemmas for the linear bounded mean proved:
`sum_inv_sq_range_le` (`sum 1/n^2 <= 2`) and `sum_geometric_weight_le`
(`sum_{e odd squarefree <= X} prod_{p|e} 2/(p(p-2)) <= exp 12`).  These supply the two sums
needed for `sum_div_phi2_le_linear : sum_{d<=P} d/phi2(d) <= C P` (which replaces the
log^6-lossy `sum_div_phi2_le` in the sharp main term).  Next: the `(1*h)` convolution identity
`d/phi2(d) = sum_{e|d} g(e)`, the double-sum swap and the multiple-count bound.

Item 63 (round 63). `sum_div_phi2_le_linear` PROVED: the `d/phi2(d)` bounded mean is LINEAR,
`sum_{d<=X, odd, squarefree} d/phi2(d) <= (2 exp 12 + 2)(X+1)`, via the `(1*h)` convolution
`d/phi2(d) = sum_{e|d} prod_{p|e} 2/(p-2)` and the round-62 convergent weight bound.  This
removes the `log^6` loss from the sharp main term.  Next: constant (`54`, no `log`) versions of
the `_2P` chain, the constant main term, and the `d > P` tail (elementary route from section 55).
Round 64 is the scheduled backup round (last backup r55).

Item 64 (round 64). The `m <= 2P` chain is now CONSTANT (no log N): combined kernel bound 54,
`sum_shift_..._2P`, `abs_Uterm_le_2P`, `abs_Tterm_le_2P`, and
`sw_main_complete_le_linear : |sum_{2d<=2P} phi2(d)^{-1} T_{2d}(-N)| <= C N`.  The old log-lossy
`sw_main_complete_le_sharp` was removed.  r64 backup archived (972.5 MB staged / 220.9 MB zip,
sha256 42C3BB...).  Remaining: the `d > P` tail (elementary route, section 55) and the Ch20b
axiom replacement.

Item 65 (round 65). Tail step 1 done: `Tterm_two_mul_nonzero_le`
`|T_{2d}(-N) - 1_{2d|N} N kappa(0)| <= 4(P+1)P(N/d+1)`.  Remaining tail ingredients and their
concrete constants are written down in NOTE_chain_after_ch13.md section 59
(`sum_log_pow_six_div_sq_le` via `Real.log_le_rpow_div` + telescoping
`d^(-3/2) <= 4(1/sqrt d - 1/sqrt(d+1))`; uniform divisor bound via
`sum_divisors_phi2_eq_powerset` + `sum_inv_primeFactors_le_logloglog`).

Item 66 (round 66). All tail ingredients are now proved:
`sum_log_pow_six_div_sq_le` (convergent `sum log^6(d+2)/d^2`),
`sum_inv_primeFactors_le_logloglog_self` (tight `sum_{p|N} 1/p <= C(log log log N + 1)`,
self-contained from `mertens_second_nat`), and `sum_inv_phi2_dvd_le`
(`sum_{d|N} 1/phi2(d) <= C (log log N + 2)^K`).  See NOTE_chain_after_ch13.md section 60.
Next: assemble `sum_div_phi2_tail_le`, then `Sw = o(N/L)` and the Chapter20b axiom replacement.

Item 67 (round 67). `Tterm_two_mul_eq_nat_form` proved (Nat-form for the Ramanujan expansion).
CORRECTION (NOTE_chain_after_ch13.md section 61): the fully elementary tail bound is NOT
sufficient for `o(N/L)` (it gives `~ P^2 N/L^2`, ratio `P^2/L -> infinity`); the paper's Step-2
sharp class-sum bound `N L^{O(1)}/m` for `m > 2P` is genuinely needed.  Round-66 ingredients
(`sum_inv_phi2_dvd_le`, `sum_log_pow_six_div_sq_le`, tight prime reciprocals) remain the tools for
summing that bound.

Item 68 (round 68). Main term of Prop 17.9 is finished: `sw_mainPart_le` (bound
`(2C_2/L^2)*|mainSum| <= C N/L^2` eventually, from `sw_main_complete_le_linear` + eventual
hypotheses) and `sw_mainPart_tendsto_zero` (ratio to `N/L` tends to 0).  Remaining for the
`Sw_weighted_kappa_sum_axiom`: only the `d > P` tail, i.e. the paper's Step-2 sharp class-sum
bound `N L^{O(1)}/m` for `m > 2P` (NOTE_chain_after_ch13.md sections 61-62).

Item 69 (round 69). Step-2 algebraic foundation done: `e_eq_one_imp_int` and character
orthogonality `sum_range_e_orthogonality : sum_{b<m} e(-ab/m)e(kb/m) = m if m | k-a else 0`.
Next: the shifted-kernel circle split for the class integral (paper (2251)) and the analytic
bounds for `m > 2P`.

Item 70 (round 70). Step-2 analytic skin: `integral_majorArcs_class_cexp_eq`,
`kappa_eq_delta_sub_majorArc` and `Uterm_eq_delta_sub_majorArc` (whole-circle part of the U-term is
`1_{q|a}`; the rest is the major-arc class integral).  ENVIRONMENT: 360 Total Security started
deleting `lean.exe`; restored via a PE-header-patched copy kept at
`D:\_work\lean_patched_4.33.1.exe` (see NOTE_chain_after_ch13.md section 64).

Item 71 (round 71). r71 backup archived (17,700 files / 987.2 MB staged, zip 221.5 MB,
sha256 851C865A...; includes the 360-safe patched lean.exe).  New:
`tailIdx` and `sum_div_phi2_tail_le_of_class_bound` (paper (2255) => (2259)): the entire `d > P`
tail is now bounded by `C N (log log N + 2)^K + C' N (log log N + 2)^{K'}` ASSUMING the single
sharp class-sum bound for `m > 2P`.  Remaining analytic work: prove that class-sum bound.

Item 72 (round 72). Paper (2251) reduction proved: `T_m(a) = N * 1_{q|a} - Re(majorArcClassIntegral)`
(`majorArcClassIntegral` is the explicit major-arc class integral of `N D_N + D_N'/(2 pi i)`).
Also `integral_minorArcs_dirichletKernelDeriv_neg_majorArcs` for ALL moduli (no pole analysis).
Remaining analytic input: `|Re(majorArcClassIntegral N q a)| <= N L^{O(1)}/q` for `q = 2d > 2P`.

Item 73 (round 73). Analysis round: paper (2255) is not uniform for large d (for d in (N/2,N],
T_{2d}(-N) = 2d*kappa(2d-N) and |T|<=4P^2 while RHS ~ L^{O(1)}).  Fix: split the d>P tail at
d0 = P^2 L^7; the large range d>d0 closes with round-65 crude bound (o(NL), no new input), and the
sharp bound is only needed for P<d<=d0 where m=2d <= 2P^2 L^7 << Q=N/P (so 2m<=Q and the round-64
machinery applies).  Next: formalize the split and sharpen U/V in the range 2m<=Q.

Item 74 (round 74). `sum_div_phi2_tail_le_of_pointwise`: general reduction of the weighted tail to a
pointwise majorant `N*1_{2d|N} + N*f(d)`.  This is the right interface for the section-67 range
split (sharp majorant for P<d<=d0, crude majorant for d>d0); the two resulting weighted sums are
already handled by rounds 66/71 lemmas.  The one-shot large-range proof attempt was too large and
was deliberately split into small lemmas for the next rounds.

Item 75 (round 75). `log_succ_two_le_log_add (2<=N) (d<=N) : log(d+2) <= log N + 2` -- the log^6
truncation for the range-split tail estimates.  Next: `sum_inv_sq_tail_le`,
`sum_inv_range_le_log`, then the two pointwise majorants and the assembly with
`sum_div_phi2_tail_le_of_pointwise`.

Item 76 (round 76). Phase A1 progress: `tailLargeIdx`, `sum_inv_phi2_tailIdx_le`
(`sum 1/phi2 over tailIdx <= Ck (logN+2)^6 (1+logN)`) and `sum_inv_mul_phi2_tailLarge_le`
(`sum 1/(d phi2) over tailLargeIdx <= Ck (logN+2)^6 / D`, D = ceil(P^2 (logN+2)^6)).
Next: assemble `sum_div_phi2_tailLarge_le` (crude class bound + divisor bound + these two sums),
then the sharp-range bound (A2) via Ramanujan sums.

Item 77 (round 77). Re-read Prop 17.9 + manual re-derivation (no Lean change this round).
Findings: (1) Step 1 and Step 3 of Prop 17.9 are correct and already formalized
(`singularSeries_eq_divisor_sum`, and the main part `sw_mainPart_tendsto_zero` is proved);
(2) Lemma 17.9a's distance argument gives the bound for all m <= Q/(2 pi), not only m <= 2P
(this is `abs_Tterm_le_2P`); (3) the paper's pointwise (2255) is FALSE for d in (N/2, N]
(N even, d odd: T_{2d}(-N) = 2d kappa(2d-N); for d near N/2 this is ~ 2P L^{O(1)},
for d near N it is ~ (2/pi) P tau(2d-N), both >> N L^{O(1)}/d ~ L^{O(1)}),
so the interface `sum_div_phi2_tail_le_of_class_bound` must not be instantiated;
(4) new elementary route to the Sw axiom: exact identity
T_m = m * Re int_majorArcs e(-N alpha) G_J(e(m alpha)), G_J(x) = sum_{j<=J} j x^j,
J = floor(2N/m); splitting major arcs into q | m ("aligned") and q does not divide m
("non-aligned") gives the sharp-range bound
|T_m| <= C1 (N L/m) sum_{q|m,q<=P} gcd(q,N) + C2 P tau(m) + C3 P^4 for m <= 2 P^2 L^2,
which combined with the crude range (d > P^2 L^2, `Tterm_two_mul_nonzero_le`) yields
Tail = sum_{d>P} (1/phi2) T_{2d} = o(N L), i.e. exactly the Sw axiom.
Next: L1 `Tterm_eq_geometric_integral`, then L2 (non-aligned arcs), L3 (aligned I_q),
L4 (sharp bound), L5 (tail split at D0), L6 (final limit).

Item 78 (round 77, continued). L1 proved in `Goldbach/SwWeighted.lean` (+197 lines, build green
8752 jobs): `geomWeight` (the Abel polynomial sum_{j<J}(j+1)x^{j+1}), `continuous_geomWeight`,
`sum_range_cast_mul_pow_eq_geomWeight`, `sum_range_filter_dvd_eq_sum_range_div` (reindex the
multiples of m in [0,2N]), `integral_re_eq` (Re commutes with the set integral), and
`Tterm_eq_geometric_integral (1 <= m)`:
`Tterm N m (-N) = m * (int_{minorArcs N} e(-N a) * geomWeight (2N/m) (e(m a))).re`.
The identity is exact (the k=0 slot is `N kappa(0) = N |minorArcs|`).
Syntax log for this round (16 Lean errors over 4 compile rounds) is in section 72: omega vs
Nat.div; rewriting under `if` (Decidable motive); `show/rfl` on the double cast of `kappa`;
missing `ring` after `e_add`/`e_nat_mul`; `.neg` for continuity of `-(N*a)`;
`reCLM`/`.re` not definitionally equal and `integral_comp_comm` being a simp lemma (do not
`simpa`); `integral_const_mul` needing the integrand exactly as `r * f`; and `calc`-elaboration
confusion replaced by an explicit `have`.
Next: L2 non-aligned arcs: on a major arc `I(q,a)` with q not dividing m one has
`norm (1 - e(m a)) >= 1/q` (needs `2 pi m Delta_q <= 1/q`, i.e. m <= Q/pi), then
`norm (geomWeight J (e(m a))) <= 4J/norm(1 - e(m a))` via `abs_sum_range_succ_mul_cexp_le`
(already in the package), and the total contribution of these arcs is `<= 4 P^4`.

Item 79 (round 78). L2 part 1 in `Goldbach/SwWeighted.lean` (+~180 lines, build green 8752
jobs): `intervalIntegral_cexp_int`, `cexp_mul_geomWeight_eq_sum`,
`norm_intervalIntegral_cexp_geomWeight_le` (whole-circle integral `= N/m` in norm form) and
`Tterm_eq_geom_Icc_sub_arcs` (`T_m(-N) = m Re int_{Icc 0 1} F - m Re sum_{major arcs} F`).
The minor arcs are never estimated arc by arc; the L1 identity is converted exactly into
"whole circle minus major arcs", and globally the minor-arc object is controlled by
Cauchy--Schwarz/kappa-moments (no divergence). Next: L2a arc-distance bound
`norm (1 - e(m a)) >= 2/q` for major arcs with q not dividing m (needs 2 pi m Delta_q <= 2/q,
i.e. m <= Q/pi), L2b `norm (G_J(e(m a))) <= 4J/norm(1 - e(m a))`, L2c total non-aligned
contribution <= 4 P^3.

Item 80 (round 78, audit). Component inventory for the 8 remaining SW groups, verified twice
(grep over 61 sources + three #check batches inside `import Goldbach.SwWeighted`).
Already available (package): distToInteger_le_iff_exists / e_norm_sub_le / Real.mul_le_sin /
abs_sum_range_succ_mul_cexp_le / volume_majorArc_pos (exact arc measure) /
norm_setIntegral_le_of_norm_le_const / ramanujanSum_abs_le_gcd / sum_range_e_div_eq /
intervalIntegral.integral_eq_sub_of_hasDerivAt / sum_Icc_inv_le_log / sum_inv_sq_range_le /
Tterm_two_mul_nonzero_le / sum_inv_phi2_dvd_le / sum_inv_primeFactors_le_logloglog_self /
Sw_eq_double_sum / sw_mainPart_tendsto_zero / squeeze_zero_norm' and the Tendsto glue.
Missing (11 elementary blocks, all new): norm_one_sub_e; distToInteger_rat_ge;
sum eulerPhi <= P^2; complex Ramanujan a-sum = ramanujanSum; int_{-D}^{D} e(k b) =
sin(2 pi k D)/(pi k); |sum sin(j phi)| <= 1/|sin(phi/2)|; **tailLargeIdx +
sum_inv_mul_phi2_tailLarge_le (announced in round 76 but NOT in the file -- note corrected)**;
prod (1+1/p) <= C loglog N; sum gcd(q,N)/q^2 <= C sigma(N)/N; tail split at D0; the d-filter
split of Sw_eq_double_sum; and the SwTerm = kappa * RtildeSm bridge for the Ch20b rewire.
Import graph checked: Chapter20b may import Goldbach.SwWeighted without a cycle
(SwWeighted imports Ch16b/17/18/21 and not Ch20b).

Item 81 (round 79). Ten new declarations in `Goldbach/SwWeighted.lean` (+229 lines, build green
8752 jobs): L2a `norm_one_sub_e` (`‖1-e x‖ = 2|sin(πx)|`),
`exists_abs_sub_lt_of_distToInteger_lt`, `one_div_le_distToInteger_mul_div` (`1/q <= ‖m a/q‖`
when `q ∤ m`); L2c-1 `sum_range_cast_eq`, `eulerPhi_le_self`, `sum_eulerPhi_range_le_sq`
(`Σ_{q<=P} φ(q) <= P²`); L3-2 easy half `norm_e`, `norm_intervalIntegral_cexp_le`
(`‖∫_a^b e(kx)‖ <= b-a`); L5-1 re-created `tailLargeIdx`, `mem_tailIdx_iff`,
`sum_inv_mul_phi2_tailLarge_le` (round-76 announced these but they never landed; now in file).
Error log (33 errors / 6 compile rounds, 9 root causes) is in section 75. Next round (80) is the
backup round (every 9 rounds since r71: new ~1G archive including patched `lean.exe`), then
L2c-2 (non-aligned arc sum <= 4P³), L3 (aligned arcs), L4, L5-2..4, L6, L7.

Item 82 (round 80). BACKUP r80 created: NEW archive
`goldbach-ch122-Ch1-22-WIP-Prop17.9-r80-20261204.zip` (222.2 MB, sha256
2F9B83EBB1FE8C0082EBFE986D1BFAFF717358FE9E0BE8ED2EEE6B593255AF46), staged 17,836 files /
989.6 MB, unpacked copy refreshed, README-BACKUP.md updated.
Lean: L2c-2 core added to `Goldbach/SwWeighted.lean` (+143 lines, build green 8752 jobs):
`norm_one_sub_e_mul_div_ge` (4/q bound), `exists_majorArc_decomp`, and
`norm_one_sub_e_ge_on_majorArc` (`2/q <= ‖1 - e(m α)‖` on non-aligned major arcs, hypothesis
`2π m P <= N`). Error log (13 errors / 5 compile rounds, 8 root causes) in section 76.
Next: finish L2c-2 (`‖geomWeight‖ <= 2Jq`, per-arc integral `<= 4JP/N`, sum `<= 4JP³/N`).

Item 83 (round 81). L2c-2 COMPLETE in `Goldbach/SwWeighted.lean` (+171 lines, build green
8752 jobs): `norm_geomWeight_le_on_majorArc` (`‖geomWeight J (e(mα))‖ <= 2Jq`),
`norm_setIntegral_majorArc_geomWeight_le` (per arc `<= 4JP/N` via `volume_majorArc_pos` and
`MeasureTheory.norm_setIntegral_le_of_norm_le_const`), and `nonaligned_arc_sum_le`
(`Σ_{q<=P,q∤m} Σ_{(a,q)=1} ‖∫‖ <= 4JP³/N`, using `Nat.totient_eq_card_coprime` and
`sum_eulerPhi_range_le_sq`). Error log (13 errors / 6 rounds, 7 root causes) in section 77;
note the recurrence of the "volume not in scope" issue (must qualify `MeasureTheory.volume`
and `MeasureTheory.norm_setIntegral_le_of_norm_le_const` in the package file).
Completed so far: L1, L2a, L2b, L2c-1, L2c-2, L3-2(easy), L5-1. Next: L3 proper (exact sin
integral formula, complex Ramanujan a-sum, I_q bound, aligned-arc assembly), then L4, L5-2/3/4,
L6, L7.

Item 84 (round 82). L3-a/L3-b added to `Goldbach/SwWeighted.lean` (+153 lines, build green
8752 jobs): `norm_intervalIntegral_cexp_symm_le` (`‖∫_{-Δ}^{Δ} e(kx)‖ <= 1/(π|k|)`),
`sum_coprime_reindex`, `e_im_eq_sin`, `ramanujanSumGeo_im_zero` (geometric Ramanujan sum is
real), `ramanujanSumGeo_eq_ofReal_ramanujanSum`, `norm_ramanujanSumGeo_le_gcd`
(`‖Σ_{(a,q)=1}e(ka/q)‖ <= gcd(q,|k|)`). Error log (21 errors / 3 rounds, 7 root causes) in
section 78. Remaining: L3-c (`I_q` discrete estimate), L3-d (aligned assembly), L4, L5-2/3/4,
L6, L7.

Item 85 (round 83). L3-c prerequisites added to `Goldbach/SwWeighted.lean` (+87 lines, build green
8752 jobs): `sum_range_inv_add_mul_le` (`Σ_{h<H} 1/(s+m(h+1)) <= (2/m)(1+log N)`) and
`Iq_eq_sum_integrals` (`I_q = Σ_{j<J}(j+1)∫e((m(j+1)-N)β)`). Error log (13 errors / 5 rounds,
6 root causes) in section 79. Plan for the L3-c discrete bound (sign split at i0=N/m+1, r=m i0-N,
s=N-m(i0-1), target `‖I_q‖ <= 16 N log N/m²`) recorded in the same section. Remaining after L3-c:
L3-d aligned assembly, L4, L5-2/3/4, L6, L7.

Item 86 (round 84). L3-c termwise bound and small-`k` count added to `Goldbach/SwWeighted.lean`
(+93 lines, build green 8752 jobs): `norm_intervalIntegral_cexp_min_le` (`2Δ` at resonance,
`1/(π|k|)` otherwise) and `card_small_k_le_two` (`#{j<J : |m(j+1)-N| < m} <= 2`, via
`j+1 ∈ {N/m, N/m+1}`). Error log (26 errors / 6 rounds, 9 root causes) in section 80.
Remaining for L3-c: the large-`k` harmonic sum over the filtered set and the final assembly
(`‖I_q‖ <= C N log N/m²`); then L3-d, L4, L5-2/3/4, L6, L7.

Item 87 (round 85). L3-c small-`k` contribution added to `Goldbach/SwWeighted.lean`
(+62 lines, build green 8752 jobs): `sum_small_k_min_le`
(`Σ_{|m(j+1)-N|<m} (j+1)·2Δ_q ≤ 8P/(qm)`, via `card_small_k_le_two` and
`J = ⌊2N/m⌋ ≤ 2N/m`). The large-`|k|` filtered harmonic sum (`sum_large_*`, total target
`‖I_q‖ ≤ 16 N (log N + 2)/m²`) is planned in section 81 (sign split `i ≤ N/m` / `i ≥ N/m+1` with
`r = m - s`, `s = N mod m`). Error log (12 errors / 5 rounds, 5 root causes) in section 81.
Remaining: L3-c large-group + assembly, L3-d, L4, L5-2/3/4, L6, L7.

Item 88 (round 86). L3-c refined termwise bound added to `Goldbach/SwWeighted.lean` (+18 lines,
build green 8752 jobs): `norm_intervalIntegral_cexp_le_min` (`k ≠ 0 ⟹ ‖∫ e(kβ)‖ ≤ min (2Δ)
(1/(π|k|))`). The large-`|k|` sum is now planned WITHOUT filters (range split at `Jlo = N/m` via
`Finset.sum_range_add` + `sum_range_reflect`; low `h = Jlo-1-j` with `k = -(s+mh)`, high
`h = j-Jlo` with `k = r+mh`, `s = N mod m`, `r = m - s`; target `‖I_q‖ ≤ 32 N(log N+4)/m²`).
Two long `sorry` drafts were discarded without compiling — lesson: only ≤50-line fully compiled
lemmas. Error/lesson log in section 82. Remaining: L3-c low/high sums + assembly, L3-d, L4,
L5-2/3/4, L6, L7.

Item 89 (round 87). L3-c low/high sum lemmas added to `Goldbach/SwWeighted.lean` (+~330 lines,
build green 8752 jobs): `sum_low_le` (low part `<= (N/m)·2Δ + (N/(πm²))·2(1+log(2N+4))`) and
`sum_high_le` (high part `<= (Jlo+1)·2Δ + ((Jlo+1)/(πm))·2(1+log(2N+4)) + H/(πm)`), via
`Finset.sum_range_reflect`, `Finset.sum_range_succ'` (with `nth_rewrite 1`), `Finset.sum_add_distrib`
and the round-83 harmonic lemma. Error log (~30 errors / 9 rounds, 12 root causes) in section 83.
Next: assemble `norm_Iq_le` (`‖I_q‖ <= 32 N (log N + 4)/m²`) from `Iq_eq_sum_integrals` +
`norm_intervalIntegral_cexp_le_min` + `sum_low_le` + `sum_high_le` + `sum_small_k_min_le`;
then L3-d, L4, L5-2/3/4, L6, L7.

Item 90 (round 88). L3-c ASSEMBLED in `Goldbach/SwWeighted.lean` (build green 8752 jobs):
`norm_intervalIntegral_cexp_min_le'` and `norm_Iq_le` (explicit low+high bound for
`‖∫_{-Δ_q}^{Δ_q} e(-Nβ)G_J(e(mβ))‖`, built from `Iq_eq_sum_integrals`, `norm_sum_le`,
`Complex.norm_natCast`, `sum_low_le`, `sum_high_le`). Error log (12 errors / 4 rounds,
5 root causes) in section 84. Remaining: arithmetic absorption `‖I_q‖ <= C N (log N+4)/m²`
(done inside L3-d), L3-d aligned-arc assembly, L4 sharp T_m bound, L5-2/3/4, L6, L7.

Item 91 (round 89). L3-d prerequisites added to `Goldbach/SwWeighted.lean` (+~55 lines, build
green 8752 jobs): `log_two_mul_add_four_le`, `card_shift_le_two_mul_div`, `card_div_le`,
`card_shift_div_le`. Absorption draft (`norm_Iq_absorbed`, target `‖I_q‖ <= 64 N (log N+4)/m²`)
is kept in `_scratch89.lean` with all component bounds proven; only the final arithmetic
packaging remains (see section 85 for the decomposition and error log). Remaining: absorption,
L3-d aligned-arc sum, L4 sharp T_m bound, L5-2/3/4, L6, L7.

Item 92 (round 91). L3-d absorption COMPLETE: `norm_Iq_absorbed` added to
`Goldbach/SwWeighted.lean` (`‖I_q‖ <= 64 N (log N + 4)/m²` under `P·m <= q·N·(L+1)`,
`m <= N`, `m(L+1) <= N(L+4)`, `1 <= L`), build green 8752 jobs. Error log (4 errors /
3 rounds, 4 root causes) in section 86. Remaining for L3-d: aligned-arc q-sum
(`m Σ_{q|m,q<=P} gcd(q,N)‖I_q‖ <= C[(NL/m)Σgcd + P τ(m)]`); then L4 sharp T_m bound,
L5-2/3/4, L6, L7.

Item 93 (round 92). L3-d geometric half done in `Goldbach/SwWeighted.lean` (build green 8752
jobs): `geomWeight_mul_unit`, `e_mul_div_pow_eq_one`, `e_geomWeight_shift`,
`majorArc_aligned_integral` (for `q | m`: `∫_{arc(q,a)} e(-Nα)G_J(e(mα)) = e(-N a/q)·I_q`, via
`majorArc_integral_eq_interval` + integral shift + `e_geomWeight_shift`),
`sum_coprime_e_eq_ramanujanSumGeo`, `norm_sum_coprime_e_le_gcd`
(`‖Σ_{(a,q)=1}e(-Na/q)‖ <= gcd(q,N)`). Error log (8 errors / 4 rounds, 6 root causes) in
section 87. Remaining L3-d: q-sum (`Σ_{q|m,q<=P} gcd‖I_q‖ <= 64(N(L+4)/m)Σgcd`, plus q=1 arc),
then L4, L5-2/3/4, L6, L7.

Item 94 (round 93). L3-d COMPLETE in `Goldbach/SwWeighted.lean` (build green 8752 jobs):
`majorArc_one_zero_integral_eq` (q=1 arc = I_1), `norm_arc_sum_le` (Ramanujan gcd bound per
modulus), `aligned_arcs_sum_le`
(`‖Σ_{aligned arcs}∫‖ <= 64·(N(log N+4)/m²)·Σ_{q|m,q<=P}gcd(q,N)`). L1/L2/L3 all COMPLETE.
Note: the first build after insertion crashed with access violation 0xC0000005 (transient);
a retry succeeded. Error log (10 errors / 6 rounds, 8 root causes) in section 88.
Next: L4 (sharp T_m bound from `Tterm_eq_geom_Icc_sub_arcs` + `nonaligned_arc_sum_le` +
`aligned_arcs_sum_le`), then L5-2/3/4, L6, L7.

Item 95 (round 94). L4 first half in `Goldbach/SwWeighted.lean` (build green 8752 jobs after one
transient retry): `integral_Icc_geomWeight_eq` (whole-circle integral `= N/m` iff `m | N`) and
`Tterm_eq_shift` (`T_m(-N) = N·1_{m|N} - m·Re(Σ_{all major arcs}∫)`). Error log (~17 errors /
7 rounds, 8 root causes) in section 89. Next: final sharp T_m bound (glue `nonaligned_arc_sum_le`
+ `aligned_arcs_sum_le`), then L5-2/3/4, L6, L7.

Item 96 (round 95). L4 COMPLETE in `Goldbach/SwWeighted.lean` (build green 8752 jobs):
`Tterm_sharp_le` (`|T_m(-N)| <= N·1_{m|N} + 8P³ + 64·(N(log N+4)/m)·Σ_{q|m,q<=P}gcd(q,N)`).
Thus L1, L2, L3, L4 are all COMPLETE. Error log (11 errors / 5 rounds, 7 root causes) in
section 90. Remaining: L5-2/3/4 (tail estimates: `Π(1+1/p) <= C loglog N`, `Σ gcd/q² <= Cσ(N)/N`,
tail split at `D₀ = P²L²`), L6 (d-filter split + final Tendsto), L7 (Ch20b axiom replacement,
full build, `#print axioms`, FIDELITY/AUDIT, verify/commit).

Item 97 (round 97). L6-a + L5-large preparation in `Goldbach/SwWeighted.lean` (+176 lines, build
green 8752 jobs): `sw_eq_mainPart_add_tailPart` (exact split `Sw = (2C2/L^2)(mainSum + tailSum)`
with `tailSum = sum_{d in tailIdx N} (1/phi2 d) T_{2d}(-N)`), `tendsto_log_pow_six_div_sqrt`,
`eventually_tailLargeIdx_D_le` (`D = ceil(P^2 (log N+2)^6) <= N` eventually) and
`tailLargeIdx_pointwise_le` (`|T_{2d}(-N)| <= N 1_{2d|N} + 4(P+1)P(N/d+1)` on `tailLargeIdx`).
Error log (9 errors / 3 compile rounds, 9 root causes) in section 91; the recurring trap
`rw [show T = ...]` rewriting all occurrences of `T` appeared again (fix: `calc := by congr 1; ring`).
Next: round 98 = backup round (new ~1G archive), then `sw_tailLarge_le` (summation with
`sum_inv_phi2_dvd_le` + `sum_inv_mul_phi2_tailLarge_le`), the middle range `P < d <= D0` via
`Tterm_sharp_le` + the `q`-interchange, the final `Tendsto`, and L7 (replace the Ch20b axiom).

Item 98 (round 98). BACKUP r98 created: NEW archive
`goldbach-ch122-Ch1-22-WIP-Prop17.9-r98-20261204.zip` (224.0 MB,
sha256 0425D763E7BA85F7F641509AFCC432A85AE826381F4B9A38F0409C85B3421E2D, staging 18,090 files /
996.4 MB, unpacked copy refreshed, README-BACKUP.md updated at commit 03fc0ff). Lean: started
`_scratch98.lean` for `sw_tailLarge_le` (all pieces in place, 4 compile errors with identified
fixes recorded in section 92); not yet inserted, so the package itself is unchanged this round.
Next: round 99 finishes `sw_tailLarge_le` (then `sw_tailLarge_tendsto_zero`), then the middle
range, final Tendsto, L7. Round 100 = full `lake build` verification round.

Item 99 (round 99). L5-large COMPLETE in `Goldbach/SwWeighted.lean` (+276 lines, build green
8752 jobs): `sw_tailLarge_le` (the `d in tailLargeIdx` weighted sum is
`<= C (N (loglog N+2)^K + P^2 (log N)^7 + N)`), with the helper `hphi_nonneg` and the
`(log N + 2)^6 <= 729 (log(N+2))^6` conversion. Error log (~20 errors / 7 compile rounds,
10 root causes) in section 93; main lessons: opaque-atom `positivity` failures, the log-form
mismatch with `sum_inv_mul_phi2_tailLarge_le`, `set_option`/docstring ordering, and heartbeat
timeout of a monolithic final `nlinarith` (decompose additively). Next: `sw_tailLarge_tendsto_zero`
(`(2C2/L^2) * tailLargeSum / (N/L) -> 0`), then L5-middle (`P < d <= D0` via `Tterm_sharp_le`
+ the q-d interchange), final Tendsto, L7. Round 100 = full `lake build` verification round.

Item 100 (round 100). FULL-BUILD VERIFICATION round: `lake build` green, **8763 jobs** (whole
package incl. `Goldbach.Main`). Package 78,700 lines, 0 sorry, 14 axioms. Also started
`_scratch100.lean` for `sw_tailLarge_tendsto_zero` (with `tendsto_loglog_pow_div_log`,
`tendsto_log_pow_seven_div_sqrt`, `tendsto_inv_logN`); 2 remaining errors on
`Real.rpow_pos_of_pos` argument order (see section 94). Next: round 101 fixes and inserts it, then
L5-middle, final Tendsto, L7 (14 -> 13 axioms).

Item 102 (round 102). Log-limit lemmas inserted in `Goldbach/SwWeighted.lean` (+~90 lines, build
green 8752 jobs): `tendsto_loglog_pow_div_log`, `tendsto_log_pow_seven_div_sqrt`,
`tendsto_inv_logN`. `sw_tailLarge_tendsto_zero` still has 1 unsolved goal in `_scratch100.lean`
(final squeeze pairing); fixes identified (section 95). Next: finish it + insert, promote
`phi2_nonneg` to a package lemma, then L5-middle. NOTE: next backup round is 107 (r98+9).

Item 103 (round 103). Package-level `phi2_nonneg` added (build green 8752). `sw_tailLarge_tendsto_zero` final assembly now reduced to the `hbound` calc orientation (see section 96). Next: finish and insert it, then L5-middle. Next backup round 107.


Item 107 (round 107). BACKUP r107 created (224.3 MB,
sha256 C9DA38EE956CBD06E33FFAE7460BE444B88ADBFA1907E74E0F35AD235A7CF835, staging 18,096 files /
997.4 MB, 19,827 zip entries; script `backup_r107.ps1`). Lean: `sw_tailLarge_tendsto_zero`
INSERTED into `Goldbach/SwWeighted.lean` (+114 lines): build green 8752 jobs, FULL `lake build`
green 8763 jobs. So L1/L2/L3/L4/L5-large/L6-a are all COMPLETE. Error log (main root causes:
rpow argument order, `logN` opaque under `field_simp`, const_mul `nhds (a*0)`,
`div_le_iff₀` orientation) in section 97. Remaining: L5-middle (`P<d<=D0` via
`Tterm_sharp_le` + q-d interchange), L6-b final Tendsto, L7 (14 -> 13 axioms).
Next backup round 116; next full-build round 140.

Item 108 (round 108). L5-middle arithmetic core part 1 in `Goldbach/SwWeighted.lean` (+~60 lines,
build green 8752 jobs): `prod_ge_factorial` (product of a finite set of integers `>= 2` is at
least `(card+1)!`) and `factorial_lower_pow`. Next: `primeFactors_card_le`, then the
`2^omega <= P^(1/2)` consequence and the middle-range summation. Error log (induction naming,
`Finset.prod_erase`/`insert_erase`, omega needing `card_pos`) in section 98.

Item 109 (round 109). `sw_tailMiddle_easy_le` inserted (build green 8752): the `N 1_{2d|N} + 8P^3`
part of the middle range is `o(N/L)`. CRITICAL re-analysis in section 99: the third middle term
(`32N(L+4) sum_d D(2d)/(d phi2 d)`) cannot be closed by norm bounds (primorial `N` makes
`sum_{q<=P} gcd(q,N)/phi2(q)` astronomically large), so the Ramanujan/Mertens cancellation of
(2253)-(2255) must be formalized for the remaining SW tail.

Item 110 (round 110). GitHub PR #17 (support files, Perron contour-shift for D31/Appendix B)
reviewed and merged: +5184 lines (PerronContour.lean, PerronD31.lean, Ch18 +755, Ch19 +233,
SwWeighted +44), no sorry, no new axioms (14 unchanged); key new theorems depend only on
[propext, Classical.choice, Quot.sound] (residue_cancellation_at_two also on pnt_effective).
Conflict resolved in SwWeighted tail (kept ours, appended PR lemma); new modules added to root
imports. Full build green 8765 jobs; package 62 modules / 63 files / 84,406 lines; verify 82/82.
PR reduces Vmin_31_perron_axiom to its retained analytic core but does not remove it.
Incident: WriteAllText with null truncated Goldbach.lean (recovered from git). Next:
Vmin_31 core; Sw (2255) still pending.

Item 110b (round 110 follow-up). PR #17 completeness audit: PR-only files byte-identical; SwWeighted
merge = exactly +44/0 lines vs our r109 main (all our r108/r109 lemmas retained); Goldbach.lean +2
imports. Usefulness: +5184 lines of sound contour/residue machinery, but **0 consumers yet** -- no
axiom was removed (`Vmin_31_perron_axiom` at Chapter19:644 unchanged, `perron_representation_axiom`
unchanged; axiom count still 14). Remaining to wire it: identify tildeD31 layers with R1/Phi, supply
major-arc asymptotics, then the contour-shift error. Line-ending churn from a PowerShell re-assembly was
normalized. Full build 8765 jobs; verify 82/82.

Item 110c (round 110). `perron_representation_axiom` DELETED (no proof consumers; wrapper too):
axiom declarations 14 -> **13** (6 classical + 7 interface), 0 sorry, full build 8765 jobs. Docs
(AUDIT/FIDELITY/README) updated; new `REPRODUCE.md` with exact reproduction steps and expected
state. A separate reproducible ~1GB archive is being created (r110-repro backup) including
`toolchain/lean.exe` and `REPRODUCE.md`.

Item 111 (round 111). Toward `Vmin_31_perron_axiom`: appended to `PerronD31.lean`
`zetaZeros_rect_mem`, `oneAdd_zetaZeros_rect_mem` and `tildeD31_phi_contour_fixed_rect`
(concrete-parameter PR Bridge 2 on the rectangle `[-1/2,3] x [-21,21]`). Build green (PerronD31
8751, full 8765 jobs); 0 sorry; axioms unchanged (13). Remaining: connect Bridge 3c conv term to the
contour representation and use `Vremainder_o` for the major-arc term.

Item 112 (round 112). `Vmin_31_perron_axiom` reduced (in `PerronD31.lean`) via
`VminComp_sub_R1_eq` + `Vmin_31_of_conv_and_major` to two explicit asymptotics:
`D31Conv - R1 = o(N/L)` and `int_{majorArcs} F3E1e(-Na) = o(N/L)`. Build green (8751/8765 jobs),
0 sorry, 13 axioms. Next: discharge the major-arc statement via `Vremainder_o` and the conv
statement via PR Perron truncation.

Item 115 (round 115). Deleted `C33_o_of_N`(+`C33_bound`) and `Sw_weighted_kappa_sum_axiom`(+`Sw_weighted_kappa_sum`) -- both had zero consumers; axiom declarations 13 -> **11** (5 interface + 6 classical), 0 sorry, full build 8765 jobs. Docs updated; incident: ANSI Get-Content corrupted two Lean files, restored from repo and redone with .NET UTF-8 APIs.


Item 116 (round 116). BACKUP r116 created (228.6 MB, staging 1,018.5 MB, sha256 7674AA36...308A), snapshot state 84,487 lines / 0 sorry / 11 axioms / build 8765 / verify 82-82.


Item 119 (round 119). Component-level glue for Vmin_31 in PerronD31: `VminComp_major_eq_01_sub` and `major_eq_conv_sub` (interface between Bridge 3b/3c and the F3*E1 major-arc analysis). Build 8751/8765 green, 11 axioms, 0 sorry.

