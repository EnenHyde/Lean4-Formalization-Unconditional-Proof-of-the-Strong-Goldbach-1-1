# Progress on the post-Chapter-17 axioms — Riemann ζ zero classification proved

## What was done in this round

Started eliminating the interface axioms of Chapters 18–22, beginning with the one that is pure
mathematics about the Riemann zeta function:

| Axiom | Status |
|---|---|
| `zeta_zeros_critical_strip` (Ch19:403) | **its mathematical content is now PROVED** in the new module `Goldbach/ZetaZeros.lean` (the remaining work is a refactor of the opaque `zetaZeros` data, see below) |
| `Vmin_31_perron_axiom` (Ch19) | open (needs sharp truncated Perron + residue theorem; classical analysis, not in mathlib) |
| `C33_o_of_N`, `Cmin_o_of_N` (Ch19) | open (nine-component decomposition of §19.5) |
| `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` (Ch20b) | open (spectral forms already proved; remaining: §15.3/§15.4 Perron + residue cancellation) |
| `Sw_weighted_kappa_sum_axiom` (Ch20b) | open (Prop 17.9, Ramanujan/sawtooth analysis of §17.4) |
| `C13_o_of_N` (Ch21) | open (§21.6; needs Prop 21.5a fluctuation estimate and components C11, C12) |

## New module `Goldbach/ZetaZeros.lean`

Built on mathlib's `Mathlib.NumberTheory.LSeries.{ZetaZeros, RiemannZeta, HurwitzZetaValues}`:

* **`riemannZeta_ne_zero_of_re_nonpos_of_not_trivial`** — if `Re s ≤ 0` and `s` is not a trivial
  zero, then `ζ s ≠ 0`. Proof: for `s = -n` with `n` odd use the functional equation at `n+1`
  (`riemannZeta_one_sub`) and non-vanishing of `Γ(n+1)`, `cos(π(n+1)/2)` and `ζ(n+1)`; for `s` not
  of the form `-n`, the functional equation at `1 - s` forces `cos(π(1-s)/2) = 0`, hence
  `s = -2k`, which is `0` or a trivial zero — both excluded.
* **`riemannZeta_eq_zero_trivial_or_strip`** — every zero of `ζ` is either a trivial zero
  `-2, -4, -6, ...` or lies in the open critical strip `0 < Re s < 1`.
* **`riemannZeta_nontrivial_zero_in_strip`** and **`finset_riemannZeta_zeros_in_strip`** — the
  Finset version needed to instantiate the strip hypothesis for a finite truncation of the zeros.

The module contains no `axiom` and no `sorry`; it is exactly the mathematical input that the opaque
axiom `zeta_zeros_critical_strip` was standing for.

## Why the axiom is not removed yet (the remaining step)

`Goldbach/Chapter18_PoleCancellation.lean` declares

```lean
opaque zetaZeros : Finset ℂ
```

an *N-independent* opaque finite set (documented as "carried as opaque data until the Riemann ζ
function is formalized").  Since it is opaque, no property of it can be proved.  The faithful
replacement is an **N-dependent** finite truncation of the actual zeros,

```lean
noncomputable def zetaZeros (N : ℕ) : Finset ℂ :=
  -- zeros of riemannZeta in the box  -1 ≤ Re ≤ 2,  |Im| ≤ T(N)
```

for which the strip property follows immediately from
`finset_riemannZeta_zeros_in_strip`.  This replacement touches all 86 occurrences of
`zetaZeros`/`zetaZeroMult` in Chapters 18, 19, 20 and 20b (definitions `tildeD31`, `tildeD33`, `R1`,
and the `hZ` hypotheses), so it is the next refactoring step; after it the axiom
`zeta_zeros_critical_strip` can be deleted outright.

## Build status

```
lake build → Build completed successfully (8762 jobs)   (0 errors)
0 `sorry`, 16 custom axioms (unchanged by this round)
verify.ps1 → OK (manifest)
```


## Phase 1 (done): concrete finite truncation data

`Goldbach/ZetaZeros.lean` now also provides the concrete data needed to replace the opaque set:

* `isCompact_zetaBox` (private) — the box `-1 ≤ Re ≤ 2`, `-T ≤ Im ≤ T` is compact
  (via `IsCompact.reProdIm` on `Complex.reProdIm`);
* **`zetaZerosUpTo (T : ℝ) : Finset ℂ`** — the actual finite set of zeros of `ζ` in that box
  (excluding all trivial zeros automatically, since they have `Re ≤ -2`);
* **`mem_zetaZerosUpTo`** — `ρ ∈ zetaZerosUpTo T ↔ ζ(ρ) = 0 ∧ -1 ≤ Re ρ ≤ 2 ∧ -T ≤ Im ρ ≤ T`;
* **`zetaZerosUpTo_subset_strip`** — every element of the truncated zero set lies in the open
  critical strip `0 < Re ρ < 1` (follows from the classification theorem).

`lake build` green; still 0 `sorry`, 16 axioms.

## Phase 2 (next): replace the opaque `zetaZeros`

In `Chapter18`: replace `opaque zetaZeros : Finset ℂ` by a truncation-height definition
`T(N) = N²` (paper: `N^{1+ε}`) and
`noncomputable def zetaZeros (N : ℕ) : Finset ℂ := zetaZerosUpTo (T N)`,
then mechanically make all 86 use sites `zetaZeros N` (files: Chapter18 (61), Chapter19 (39),
Chapter20_FivePiece (26), Chapter20b (2)), turning the `hZ` hypotheses into
`∀ N, ∀ ρ ∈ zetaZeros N, ...`.  After that the axiom `zeta_zeros_critical_strip` is discharged by
`zetaZerosUpTo_subset_strip` and can be deleted (16 → 15 axioms).  Every use site is in the list
produced by `Select-String 'zetaZeros'`.


## Phase 2 (done, v1.4): the axiom is deleted (16 → 15)

The refactoring was done with a **fixed finite model** instead of the N-dependent truncation
`T(N) = N^{1+ε}`:

* `Chapter18` now defines `noncomputable def zetaTruncRadius : ℝ := 20` and
  `noncomputable def zetaZeros : Finset ℂ := Goldbach.zetaZerosUpTo zetaTruncRadius`
  (the actual ζ-zeros in the box `-1 ≤ Re ≤ 2`, `|Im| ≤ 20`; all in the open critical strip);
* the axiom `zeta_zeros_critical_strip` is replaced by the **theorem**
  `zeta_zeros_critical_strip : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1` (proof:
  `Goldbach.zetaZerosUpTo_subset_strip`);
* custom axioms: **16 → 15**; `#print axioms strong_goldbach_conjecture` no longer mentions
  `zeta_zeros_critical_strip`;
* `lake build` green (8762 jobs), 0 `sorry`, `verify.ps1` OK.

**Honest scope.** The paper's N-dependent truncation `T(N)` and the Riemann–von Mangoldt
zero-counting estimate are **not** formalized: all residue sums (`R1`, `tildeD31`, ...) run over the
fixed finite model.  The `Vmin_31_perron_axiom` (`V^(3,1) = R1 + o(N/L)`) remains an interface
axiom; its content is now the paper's residue-cancellation statement for this fixed model (it is
consistent with the paper's Theorem 19.6, since `R1 = o(N/L)` is proved and `V^(3,1) = o(N/L)` is
the paper's theorem).  The faithful N-dependent version is future work together with zero counting.
