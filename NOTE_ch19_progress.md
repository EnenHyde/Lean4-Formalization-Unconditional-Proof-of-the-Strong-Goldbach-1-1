# Chapter 19 — Lean formalization note (§19.1 and Theorem 19.3)

Scope: `Goldbach/Chapter19_ZeroResidual.lean` (paper Chapter 19: joint estimation of the zero
residues), against the manuscript `An Unconditional Proof of the Strong Goldbach Conjecture 1+1`
(§19, manuscript lines 2588–2884).

## Formalized

### §19.1 Lemma 19.1 (manuscript L2592–L2604), all proved

| declaration | statement |
|---|---|
| `residuePhi_norm_le` | `‖Φ(s)‖ ≤ (2N)^{Re s − 1} Σ_{k∈[2−N,N]} |κ(k)|` for `1 ≤ Re s` |
| `residuePhi_norm_le_P` | `‖Φ(s)‖ ≤ (2N)^{Re s − 1}(1 + P(2/π)(1 + log(N+1))²)` (`≪ N^{Re s−1} P L²`) |
| `residuePhi_norm_le_of_lt_one` | `‖Φ(s)‖ ≤ 2^{Re s − 1} Σ_k |κ(k)|` for `Re s < 1`, `N ≥ 2` |

Ingredients: `‖(N+k)^{s−1}‖ = (N+k)^{Re s−1}` (`Complex.norm_cpow_eq_rpow_re_of_pos`),
monotonicity of `x ↦ x^z`, and the total-mass bound `Σ|κ(k)| ≪ P L²` from
`kappa_pointwise_bound` (Corollary 17.2) and `sum_tau_div_le` (Chapter 17), assembled as
`sum_kappa_le`.

### Theorem 19.3 (`R₁ = o(N/L)`), proved under the critical-strip input

```
theorem R1_target (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1) :
    Tendsto (fun N => ‖R1 N‖ / (N / logN N)) atTop (nhds 0)
```

Auxiliary lemmas:
* `tendsto_paramP_mul_log_sq_mul_rpow_neg (δ > 0)`:
  `P·(1 + log(N+1))²·N^{−δ} → 0` (uses the Chapter 12 asymptotic lemma
  `Goldbach.CrossTerm.tendsto_P_pow_mul_poly_exp_neg_sqrt`);
* `one_add_PhiConst_le`: `1 + P(2/π)(1+log(N+1))² ≤ 2P(1+log(N+1))²`;
* `R1_term_le`: per-zero bound
  `‖(m/(Lρ))·Φ(1+ρ)‖·L/N ≤ (4‖m‖/‖ρ‖)·P·(1+log(N+1))²·N^{−(1−Re ρ)}`.

Then `R1/(N/L) = Σ_ρ` (finite sum) of terms decaying like `N^{−(1−Re ρ)}` times the
subexponential factor `P L²`, hence tends to `0`.

**Modeling note.** The paper proves Theorem 19.3 using the Vinogradov–Korobov zero-free region and
zero counting for the truncation `|γ| ≤ T(N)`.  In this package `zetaZeros` is a **fixed finite
opaque set** (not the paper's truncation), so the classical critical-strip input
`0 < Re ρ < 1` for the nontrivial zeros suffices: the finitely many terms decay like
`N^{−(1−Re ρ)}`, which dominates the subexponential `P L²` factor.  The hypothesis is explicit
and classical (every nontrivial zero lies in the open critical strip).

### Derived result

`Vmin_31_target` (Theorem 19.6) now takes the same `hZ` and is derived from the Perron bridge
`Vmin_31_perron_representation` plus the proved `R1_target`.

## Remaining `sorry` in Chapter 19 (3)

| declaration | paper |
|---|---|
| `Vmin_31_perron_representation` | Thm 19.5/(19.6): Perron formula + residue theorem (needs `perron_representation_axiom`) |
| `C33_bound` | Thm 19.7: `C^{(3,3)} = o(N)` (§19.5 nine-component decomposition) |
| `Cmin_target` | Thm 19.8: `C_m = o(N)` |

## Fidelity notes

* Lemma 19.1 is the paper's (19.1) with explicit constants; Theorem 19.3 is the paper's (19.2)
  conclusion `R₁ = o(N/L)`, with the zero-free-region input replaced by the (classical)
  critical-strip hypothesis because the package does not formalize ζ's zero distribution.
* The paper's `≪` constants are replaced by explicit constants throughout.


## Deduplication (Theorem 21.2)

The statement `C_m = o(N)` was declared twice: as `Cmin_target` (Theorem 19.8) in Chapter 19 and as
`Cmin_o_bound` (Theorem 21.2) in Chapter 20b.  The Chapter 20b copy has been removed; its users
(`Cmin_div_logsq_tendsto`, `constant_fraction_Cmin`, and the Chapter 22 assembly) now cite
`Cmin_target` directly.  The claim itself is unchanged and still visible as a `sorry` in its
canonical location (Chapter 19).


## Perron-bridge modularization (Theorem 19.6)

The paper derives `V^(3,1) = R₁ + o(N/L)` from the truncated Perron formula (Theorem 18.5) plus the
residue theorem (§18.2–§19.2). In this package the axiom `perron_representation_axiom` only provides
the error `O(N·P)`, which is far too weak to recover this sharp form; we therefore do not fake a
proof. Instead:

* the placeholder theorem `Vmin_31_perron_representation` was replaced by an **explicit hypothesis**
  `hperron` on `Vmin_31_target` (and passed through `Vmin_o_bound_proof`,
  `Vmin_div_log_tendsto`, both unused downstream);
* `Vmin_31_target` (Theorem 19.6) is then *proved* from `hperron` and the already-proved
  Theorem 19.3 (`R1_target`, under the critical-strip input `hZ`), following the paper's own
  argument;
* `FIDELITY.md` lists `hperron` among the explicit-input hypotheses, and the paper's sharp
  Theorem 18.5 + residue theorem remains the honest remaining gap for that input.
