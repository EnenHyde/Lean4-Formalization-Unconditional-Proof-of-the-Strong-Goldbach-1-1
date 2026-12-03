# Chapter 19 — Lean formalization note (§19.1 complete)

Scope: `Goldbach/Chapter19_ZeroResidual.lean` (paper Chapter 19: joint estimation of the zero
residues), against the manuscript `An Unconditional Proof of the Strong Goldbach Conjecture 1+1`
(§19, manuscript lines 2588–2884).

## Formalized: §19.1 pointwise bound for `Φ` (Lemma 19.1, manuscript L2592–L2604)

Paper statement: for `Re s ≥ 1`,
`|Φ(s)| ≤ (2N)^{Re s - 1} Σ_k |κ(k)| ≪ N^{Re s - 1} P L²`  (19.1);
for `Re s < 1`, `|Φ(s)| ≤ 2^{Re s - 1} Σ_k |κ(k)|`.

Lean (all proved, no `sorry`):

| declaration | statement |
|---|---|
| `residuePhi_norm_le` | `‖Φ(s)‖ ≤ (2N)^{Re s - 1} Σ_{k∈[2-N,N]} |κ(k)|` for `1 ≤ Re s` |
| `residuePhi_norm_le_P` | `‖Φ(s)‖ ≤ (2N)^{Re s - 1}(1 + P(2/π)(1 + log(N+1))²)` |
| `residuePhi_norm_le_of_lt_one` | `‖Φ(s)‖ ≤ 2^{Re s - 1} Σ_k |κ(k)|` for `Re s < 1`, `N ≥ 2` |

Proof ingredients (as in the paper): `‖(N+k)^{s-1}‖ = (N+k)^{Re s - 1}` for `N+k > 0`
(mathlib `Complex.norm_cpow_eq_rpow_re_of_pos`), monotonicity of `x ↦ x^{Re s - 1}` for `Re s ≥ 1`
(`Real.rpow_le_rpow`), the total-mass bound `Σ_k |κ(k)| ≪ P L²` from the pointwise Ramanujan bound
`|κ(k)| ≤ P τ(|k|)/(π|k|)` (Chapter 17, `kappa_pointwise_bound`, Corollary 17.2) and
`Σ_{j≤N} τ(j)/j ≤ (1 + log(N+1))²` (Chapter 17, `sum_tau_div_le`; the paper's interchange
`Σ_{k≤N} τ(k)/k = Σ_{d≤N} (1/d) Σ_{m≤N/d} (1/m)`), assembled as `sum_kappa_le`.

## Remaining `sorry` in Chapter 19 (4)

| declaration | paper | status |
|---|---|---|
| `Vmin_31_perron_representation` | Thm 19.5 / (19.6), Perron bridge | analytic (Perron formula + residue theorem; the package's `perron_representation_axiom`) |
| `R1_target` | Thm 19.3, `R₁ = o(N/L)` | analytic: needs the Vinogradov–Korobov zero-free region and zero counting; in this package `zetaZeros` is a fixed finite opaque set (not the paper's `|γ| ≤ T(N)` truncation), so a critical-strip input would suffice — planned next |
| `C33_bound` | Thm 19.7, `C^{(3,3)} = o(N)` | §19.5 nine-component decomposition |
| `Cmin_target` | Thm 19.8, `C_m = o(N)` | §19.5 |

## Fidelity notes

* Lemma 19.1 is formalized for the package's `residuePhi` (`Phi(s) = Σ_{k∈[2-N,N]} κ(k)(N+k)^{s-1}`),
  exactly as in the paper, with the same two regions of `Re s`.
* The paper's `≪` constants are replaced by explicit constants (`2`, `2/π`, `exp(−c…)` not needed).
* The paper's §19.2–§19.5 targets are not yet formalized (they need the zero-free region,
  zero-counting, and the nine-component decomposition of `C^{(3,3)}`).
