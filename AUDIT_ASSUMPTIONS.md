# Audit of assumptions, hypotheses and the scope of the formalized theorem

This file records the result of a full assumption audit of the Lean package
(`#check` / `#print axioms` were run on every declaration below).

## 1. What exactly is proved? (scope of the final theorem)

`Goldbach/Main.lean`:

```lean
theorem strong_goldbach_conjecture :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N
```

`goldbachReps N` is the number of ordered prime pairs `(p,q)` with `p + q = N`, so
`0 < goldbachReps N` is exactly "`N` is a sum of two primes".

This is the statement of the paper's **Theorem 21.3**: *every sufficiently large even `N` is a sum
of two primes*, with an **existential, ineffective** threshold `N₀` (the paper's Theorem 21.4 says the
ineffectivity comes from Siegel–Walfisz).

It is **not** the classical "strong Goldbach conjecture" in the form

```lean
∀ N : ℕ, Even N → 2 < N → 0 < goldbachReps N        -- every even N > 2
```

The transition between the two forms requires **(i) an explicit/effective threshold `N₀`** and
**(ii) a finite verification of all even `N < N₀`**.  Neither is available:

* Theorem 21.3's `N₀` is ineffective (Siegel–Walfisz), so it yields **no computable threshold**;
* the paper's Theorem 21.7 / Appendix J claim an explicit threshold `N₀' = e^{10^36}`
  (Appendix J, Summary), which is far beyond the range covered by numerical verification
  (`≈ 4·10^18` for the strong Goldbach conjecture, in the literature).  Moreover that
  "sharp bound ⇒ explicit constant" passage uses the very `o(·)` estimates of the main text, which
  by themselves give no explicit constants; formalizing Appendix J would require effective
  quantitative versions of all sharp bounds.

Accordingly the package provides

```lean
theorem strong_goldbach_of_finite_check (M : ℕ)
    (hlarge : ∀ N : ℕ, M ≤ N → Even N → 0 < goldbachReps N)
    (hsmall : ∀ N : ℕ, Even N → 2 < N → N < M → 0 < goldbachReps N) :
    ∀ N : ℕ, Even N → 2 < N → 0 < goldbachReps N
```

which makes the missing finite verification an explicit input.  **The classical all-even-`N` form is
not claimed.**

## CURRENT STATUS (round 207): 7 axioms — read this first

The authoritative current inventory is **7 axioms = 4 interface + 3 classical**:

* interface: `Vmin_31_perron_axiom` (Ch19), `Cmin_o_of_N` (Ch19),
  `Vmin_11_o_of_NL` (Ch20b), `Vmin_21_o_of_NL` (Ch20b);
* classical: `vinogradov_korobov_L_bound` (Ch9a), `pnt_effective`, `pnt_third_order`,
  `totient_sum_estimate`, `siegel_walfisz` (Lit.).

Since round 110 the following were removed: `perron_representation_axiom` (unused; r110),
`C33_o_of_N`/`C33_bound` and `Sw_weighted_kappa_sum_axiom`/`Sw_weighted_kappa_sum` (unused; r115),
`sum_log_sq_primes` (**proved**; r186–187), `C13_o_of_N`/`C13_bound` (unused; r197).
Sections 2a/2c below are a **historical snapshot** (they still mention deleted axioms and old counts).
## 2. Custom axioms (13) and whether they are provable

### 2a. Classical inputs (6)

| Axiom | Statement | Provable? |
|---|---|---|
| `pnt_effective` (Lit.:206) | PNT with effective zero-free region, `ψ,θ = x + O(x e^{-c√log x})`, `M = O(...)` | true classical theorem; not in mathlib in this effective form (mathlib has PNT but not the explicit zero-free region) |
| `pnt_third_order` (Lit.:215) | `π(N) = N/L + N/L² + 2N/L³ + O(N/L⁴)` | follows from PNT with zero-free region; provable in principle but not currently formalized |
| `sum_log_sq_primes` (Lit.:220) | `Σ_{p≤N} log²p = N log N − N + O(N(log N)^{-C})` | elementary consequence of PNT; provable in principle |
| `totient_sum_estimate` (Lit.:235) | `Σ_{q≤X} φ(q)/q = (6/π²)X + O((log X)²)` | elementary; provable in principle |
| `siegel_walfisz` (Lit.:246) | Siegel–Walfisz theorem (ineffective) | true classical theorem; **not** in mathlib; the source of ineffectivity of `N₀` |
| `vinogradov_korobov_L_bound` (Ch9a:47) | pointwise Vinogradov–Korobov bound for Dirichlet L-sums | true classical theorem; not in mathlib |
| ~~`perron_representation_axiom` (Ch18:156)~~ | ~~truncated Perron formula with residue theorem~~ | **DELETED (round 110): the axiom had no proof consumers; the sharp `Vmin_31` route uses the explicit hypothesis `hperron`, and PR #17 supplies genuine contour machinery.** |

### 2b. ~~Classical fact about opaque data~~ (now proved and deleted)

| Axiom | Statement | Provable? |
|---|---|---|
| ~~`zeta_zeros_critical_strip`~~ | ~~`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`~~ | **DELETED (proved).** `Chapter18` defines `zetaZeros` as the concrete finite model `Goldbach.zetaZerosUpTo 20` (actual ζ-zeros in the box `-1 ≤ Re ≤ 2`, `|Im| ≤ 20`), and `Chapter19.zeta_zeros_critical_strip` is now a theorem (`Goldbach.zetaZerosUpTo_subset_strip`), resting on the zero classification `riemannZeta_eq_zero_trivial_or_strip`. Custom axioms: **14 → 13 → 11**. |

### 2c. Paper results packaged as interface axioms (7)

These are the paper's own claims; they are **not proved** in the package.  Each one is
"provable in principle" only by completing the corresponding analytic proof:

| Axiom | Paper result | Why not proved here |
|---|---|---|
| `Vmin_major_arc` (Ch12:111) | **Theorem 12.2**: major-arc estimate `V_𝔐 = 𝔖(N)N/L²(1+o(1))` | needs the full major-arc/Type-I expansion with VK bound; the paper's §12 argument (with many "standard" estimates) is not formalized |
| `Vmin_31_perron_axiom` (Ch19:411) | `V^(3,1) = R₁ + o(N/L)` (§18.2–§19.2) | sharp truncated Perron + residue theorem; the existing Perron axiom is too weak (`O(N·P)` error) |
| `C33_o_of_N` (Ch19:411) | Theorem 19.7: `C^(3,3) = o(N)` | §19.5 nine-component analysis |
| `Cmin_o_of_N` (Ch19:415) | Theorem 19.8: `C_𝔪 = o(N)` | §19.5 nine-component analysis |
| `Vmin_11_o_of_NL` (Ch20b:150) | Theorem 15.7: `V_𝔪^(1,1) = o(N/L)` | §15.3 Perron + residue cancellation (its **spectral form is proved**: `V11_spectral_kappa`) |
| `Vmin_21_o_of_NL` (Ch20b:154) | Theorem 15.9: `V_𝔪^(2,1) = o(N/L)` | §15.4 (spectral form proved: `V21_spectral_kappa`) |
| `Sw_weighted_kappa_sum_axiom` (Ch20b:333) | Proposition 17.9: `Σκ(k)R̃^sm(k) = o(N/L)` (paper (17.12)) | §17.4 Ramanujan/sawtooth double sums |
| `C13_o_of_N` (Ch21:4525) | Proposition 21.6: `C_𝔪^(1,3) = o(N)` | §21.6 zero-crossing analysis (spectral form proved: `C13_spectral_kappa`) |

Note that the paper's **Theorem 20.5** (five-piece decomposition, the paper's route to
`C^(3,3) = o(N)`) is formalized only as a *conditional* theorem (`Chapter20_FivePiece.theorem_20_5`,
hypotheses `hB1`, `hB2`, `hFive`, `hC33`); the interface axiom `C33_o_of_N` bypasses it.  So the
paper's own proof route for Theorem 19.7 is not fully represented.

## 3. Explicit hypotheses of conditional theorems: can they be discharged?

The package has many theorems that take a paper statement as an explicit hypothesis (`hZ`, `hperron`,
`hV`, `hC`, `hMajor`, `hB1`, `hB2`, `hFive`, `hC33`).  After the interface axioms were introduced,
several are dischargeable; unconditional versions were added where possible:

| Conditional theorem | Hypothesis | Discharged? |
|---|---|---|
| `R1_target` | `hZ` (critical strip) | **yes** → `R1_target_unconditional` (uses `zeta_zeros_critical_strip`) |
| `Vmin_31_target` | `hZ`, `hperron` | **yes** → `Vmin_31_target_unconditional` |
| `Vmin_div_log_tendsto` | `hZ`, `hperron` | **yes** → `Vmin_div_log_tendsto_unconditional` |
| `Vmin_o_bound_proof` | `hZ`, `hperron` | **yes** — instantiated inside the proved `Vmin_target` |
| `constant_fraction_Vmin` | `hV` | **yes** → `constant_fraction_Vmin_unconditional` (uses `Vmin_target`) |
| `constant_fraction_Cmin` | `hC` | **yes** → `constant_fraction_Cmin_unconditional` (uses `Cmin_target`) |
| `fluctuation_bound` | `hV` | **yes** → `fluctuation_bound_unconditional` |
| `C11_classical_count` | `hMajor` (major-arc Type-I main term, Thm 13.5 form) | **no** — no axiom states it; it is a paper result (§13) not yet formalized |
| `theorem_20_5` | `hZ`, `hB1`, `hB2`, `hFive`, `hC33` | **partly**: `hZ` ← `zeta_zeros_critical_strip`, `hC33` ← `C33_o_of_N`; `hB1`, `hB2`, `hFive` are paper §20 estimates with no axiom (off the final theorem's dependency chain) |
| `edge_iff_C33`, `equivalence_chain`, `equivalence_chain_part12` | `hZ`, `hB1`, `hB2`, `hFive` | **partly** (same as above) |
| `beta_convolution_identity`, `edge_identity`, `edgePiece_eq_R2sum_sub` (Ch20) | `hZ` | **yes**, via `zeta_zeros_critical_strip` (no separate corollary added; trivially instantiable) |
| `difference_term_coefficient_bound` (Ch18) | `hZ` | **yes**, via `zeta_zeros_critical_strip` |

## 4. What is missing for the classical statement (all even N > 2)

1. **Effective or explicit `N₀` from the main theorem.**  Theorem 21.3's `N₀` is ineffective; one
   would need either an effective version of the exceptional-character/Siegel–Walfisz step or the
   explicit constant-fraction route of Theorem 21.7 (claimed `N₀' = e^{10^36}` in Appendix J).
2. **A formalized finite verification** for all even `N < N₀`.  With `N₀' = e^{10^36}` this is far
   beyond any computational verification (known verification of the strong Goldbach conjecture
   covers `N ≲ 4·10^18`).  For the classical statement one would need `N₀` in that verified range,
   which the paper does not provide.
3. Consequently, even if **all 16 axioms were proved**, the formalized result would still be the
   paper's "sufficiently large even `N`" theorem, not the classical all-even-`N` conjecture.
   `strong_goldbach_of_finite_check` (Main.lean) states exactly the additional finite-check input.

## 5. How to re-run this audit

```lean
import Goldbach.Main
#print axioms strong_goldbach_conjecture
#check strong_goldbach_conjecture
#check strong_goldbach_of_finite_check
#check Vmin_target
#check Cmin_target
#check constant_fraction_Vmin_unconditional
#check fluctuation_bound_unconditional
#check C11_classical_count
#check theorem_20_5
```

`#print axioms strong_goldbach_conjecture` (current state) reports the 4 interface axioms used by
the final theorem plus the classical ones (the obsolete `zeta_zeros_critical_strip` is gone):

```
Cmin_o_of_N, Vmin_11_o_of_NL, Vmin_21_o_of_NL, Vmin_31_perron_axiom,
Vmin_major_arc, pnt_effective, pnt_third_order, siegel_walfisz,
vinogradov_korobov_L_bound,
propext, Classical.choice, Quot.sound
```


## Authoritative axiom status (round 110+, supersedes older counts above)

The package declares exactly **10 axioms**:

  `Cmin_o_of_N` (Ch19), `Vmin_11_o_of_NL` (Ch20b), `Vmin_21_o_of_NL` (Ch20b),
  `Sw_weighted_kappa_sum_axiom` (Ch20b), `C13_o_of_N` (Ch21);
* 5 classical external axioms: `vinogradov_korobov_L_bound` (Ch9a), `pnt_effective` (Lit.),
  `pnt_third_order` (Lit.), `totient_sum_estimate` (Lit.),
  `siegel_walfisz` (Lit.).

History: the package had 14 declared axioms up to round 109 (5 interface + 7 classical, including
`perron_representation_axiom` in Ch18). PR #17 added **no** axiom. In round 110 the unused
`perron_representation_axiom` (no proof consumers; only docstring mentions) was deleted, giving
**14 -> 13**. Any older text in this file mentioning 15/16/17 axiom counts is historical book-keeping
from earlier rounds and is superseded by this section.
