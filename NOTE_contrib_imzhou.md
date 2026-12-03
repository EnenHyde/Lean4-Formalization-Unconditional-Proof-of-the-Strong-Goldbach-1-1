# Review of the external pull requests (#3, #4, #5, #8, #9, #10) and what was integrated

Author of the six PRs: `imzhou` (AI-assisted, "Made with Cursor"). All six are **OPEN** and
**CONFLICTING** against the current `main`, because the package has advanced substantially since
their base commits (several targets they touch have since been proved, re-stated, or withdrawn in
this repository).

## What the PRs propose

All PRs share one strategy: *replace remaining `sorry`s by documented `axiom`s* ("interface"
convention, in the style of the pre-existing `perron_representation_axiom`), add a few genuinely
proved spectral/reindexing lemmas, and update README/NOTE files.

| PR | base | content | genuinely proved part | new axioms | verdict |
|---|---|---|---|---|---|
| #3 "Close Type I targets in Ch20b (C11, V11, V21)" | `f04e494` | corrected `rConvV11`, new `rConvV21` (Ch15), spectral reindexing + `V11/V21_spectral_kappa`, then assembles `Vmin_11/21_target` | reindexing + spectral κ-forms (~100 lines) | `typeI_V11_residue_bound`, `typeI_V21_residue_bound` | `C11_classical_count` part is **superseded** (proved here in an earlier round via the Ch16 decomposition + `hMajor`); the residue axioms are **not adopted** |
| #4 "hFive interface" | `f04e494` | `rConv33`, `C33_spectral_kappa`, then `five_piece_C33_R2sum` axiom + corollaries | `rConv33` / `C33_spectral_kappa` (~90 lines) | `five_piece_C33_R2sum` | axiom **not adopted**; spectral lemma is useful groundwork |
| #5 "Cmin/C13 interface" | `24fa11b` | `rConv13`, `C13_spectral_kappa`, then `Cmin_o_of_N` / `C13_o_of_N` axioms | `rConv13` / `C13_spectral_kappa` (~80 lines) | 2 | axiom **not adopted**; spectral lemma is useful groundwork |
| #8 "Chapter 20c: 2-D oscillatory integral" | `11e8ad9` | new module `Chapter20c_OscillatoryIntegral.lean`: phase `Φ₂d` rewrite, derivative formulas, **Lemma 20.6.4.8a**; §20.6.4.8 size bound as axiom | the whole module except the final size bound (~250 lines) | `oscillatory_integral_2d_bound` | **proved part integrated**; size bound left as a deferred target |
| #9 "Close all remaining sorries" | `7a513f5` | converts all remaining `sorry`s into 10 named axioms (+ critical-strip axiom), proves assembly glue, `Vmin_target := Vmin_o_bound_proof` | assembly projections only | 11 | **not adopted** — "0 sorry" via axioms; also re-introduces the ledger-style `Vmin_target` closure that was explicitly revoked earlier |
| #10 "Compress synthesis axioms" | `4e73172` | stacks on #9: one conjunctive axiom `paper_synthesis_leaves`, proves `twin_prime_constant_pos` | **twin-prime constant proof** (Ch10) | 1 | twin proof **integrated** (axioms 11→10); the conjunctive axiom is **not adopted** — moreover it bundles the *old* statements of Prop 17.9 and Lemma 17.10a, which were shown false/withdrawn in this repository |

## What was integrated now

1. **`twin_prime_constant_pos`** (Chapter 10): the previous custom axiom is replaced by the PR #10
   proof (every Euler factor positive; the logarithms are summable, so the infinite product is a
   positive exponential).  Build succeeds; custom axioms **11 → 10**.
2. **Chapter 20c** (`Goldbach/Chapter20c_OscillatoryIntegral.lean`, 267 lines): the paper's
   two-dimensional phase of §20.6.4.8 and **Lemma 20.6.4.8a** in the sharp form
   `log N ≤ max |∂ₓΦ₂d| |∂ᵧΦ₂d|` on the positive quadrant, plus the paper phase-rewrite identity
   `Φ₂d = (x+y)log N + x log(2x/(x+y)) + y log(2y/(x+y))`.  The §20.6.4.8 *size* bound (2-D
   partition-of-unity integration by parts + discretization) is not formalized and is recorded as a
   deferred target.

State after integration: `lake build` succeeds (8760 jobs), **7 `sorry`s**, **10 custom axioms**,
`verify.ps1` → OK.

## Why the `sorry` → `axiom` packaging was not adopted

* The repository's policy (set in earlier rounds) is: *unfinished analytic steps stay visible as
  `sorry` (or as explicit hypotheses of conditional theorems), they are not replaced by
  axioms*; `axiom`s are reserved for the classical external results explicitly approved by the
  paper's author (`pnt_effective`, Siegel–Walfisz, Perron, …).
* `#9`/`#10` would make the final theorem depend on axioms that assert precisely the paper results
  still unformalized (Type I, nine-component, Ch17 leaves), i.e. "0 sorry" without proof — the
  ledger-style closure that was rejected earlier for `Vmin_target`.
* `#10`'s conjunctive axiom still asserts the *old* statements of Prop 17.9 (`Sw_weighted_kappa_sum`)
  and Lemma 17.10a (`RCount_expansion`), which were found to be mis-stated/false and corrected or
  withdrawn in this repository (see `NOTE_ch20_progress.md`), so merging it would re-introduce
  false assertions.

## Candidate follow-ups (if desired)

* Port the genuinely proved spectral lemmas of PR #3/#4/#5 (`rConvV11/V21/33/13`,
  `V11/V21/C33/C13_spectral_kappa`) onto the current `main` — useful groundwork for genuinely
  proving the remaining targets, with no change to the `sorry`/axiom counts.
* If the release-level goal is "0 `sorry`", the axiom-interface route is available, but it should be
  a *separate, clearly labelled* branch/tag (e.g. `interface-axioms`) and the README must state that
  the final theorem rests on the listed axioms — decide before adopting.


## PR #14 (same author): Mertens I → II → III (integrated)

Opened against the (renamed) repository
`Qinzt-foreer/Lean4-Formalization-Unconditional-Proof-of-the-Strong-Goldbach-1-1`.
Content: a new module `Goldbach/Mertens.lean` proving, from the effective PNT already available in
the archive, Mertens I (`mertens_first_nat`), Abel-form Mertens II (`mertens_second_nat`) and
**Mertens III** (`mertens_third_theorem`), and removing the `mertens_third_theorem` custom axiom
from `Literature.lean`; Chapter 10 / Chapter 16b are rewired to the proved theorem and the
duplicated local Mertens blocks are dropped from Chapter 10.

Integration: the new module was ported onto the current `main` (the PR's patch did not apply
cleanly because the two repositories' Chapter 9/10 files differ slightly); the two duplicated
Mertens blocks (428 lines) were removed from `Chapter10_SingularSeries.lean`, the axiom removed from
`Literature.lean`, the imports wired, and the full build re-verified. **Custom axioms: 18 → 17**
(`mertens_third_theorem` is now a theorem). This is a genuine proof contribution — no new axioms.
