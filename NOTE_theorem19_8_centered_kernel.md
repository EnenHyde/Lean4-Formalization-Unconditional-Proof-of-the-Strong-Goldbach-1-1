# Theorem 19.8 and the centered zero sum in §20.6

Theorem 19.8 asserts (19.11), $\mathcal C_{\mathfrak m}=o(N)$. Equation (19.8) is the nine-component expansion. The table locates the results of [the Lean module](Goldbach/Chapter20d_ZeroFluctuation.lean) in the manuscript's argument.

Section and equation references follow the English TXT titled *An Unconditional Proof of the Strong Goldbach Conjecture 1+1*. Its title page gives the DOI below. The SHA-256 of the exact TXT used for line references is `b7d528ef89a2ec0a916a453e68fe2fbcb9c8efda4d388141120adf20de222448`. [Manuscript DOI](https://doi.org/10.5281/zenodo.24364735)

| Step | What the argument uses |
|---|---|
| Corollary 14.8 → (19.8) | With $S=F_{\le V}$, the exact decomposition is $F=F_1+F_2+F_3+S$. Squaring leaves $2FS-S^2$ in addition to the nine products. Its minor-arc integral needs an $o(N)$ bound. |
| (19.9) | After symmetry, the eight terms to estimate are $C_{11}+2C_{12}+C_{22}+2C_{13}+2C_{23}$. The manuscript treats these independently of Theorem 20.5. |
| §19.5 and §20.5 → (19.10) | Pole cancellation, single-zero residues and the contour, difference and truncation estimates are used to pass from $C_{33}$ to $\mathcal R_2^{\rm sum}$ with error $o(N)$. Proposition 20.1 splits the latter as $T_0+T_1$. B2 is the bound for $T_0$. B1 controls the off-diagonal, diagonal and regular difference-frequency terms in the edge identity of Proposition 20.4. |
| Theorem 20.5 | The required forward estimate is $T_1=o(N)$ along even integers, with $T=N^{1+\varepsilon(N)}$ and $2-N\le k\le N$. The manuscript treats the low-frequency baseline and $\beta$ layer, then the far-band constant, $\beta$ and entropy terms. The entropy estimate distinguishes $k=0$ from $k\ne0$. |
| (19.9) and (19.10) → (19.11) | Both estimates are needed. The current Lean interface for Theorem 20.5 takes a bound on $C_{33}$ as a premise. The current §19.5 target takes a limit over all natural numbers. |

## What Lean checks

The module uses the positive ordinates of the actual zeros up to $T(N)$ and their analytic multiplicities. It proves the entropy phase identity, the substitution $X\mapsto X/2$, the scalar Laplace transform and the resulting square identity for the **full finite positive-ordinate double sum**, including the diagonal. Taking norms bounds this sum by a weighted integral of $|F_k|^2$. Applying the identity to the far-band restriction $\gamma_1+\gamma_2>P$ also requires accounting for the omitted pairs.

There is also a phase to track before applying the square identity. The far-band display in §20.6.4.1 uses $X^{i(\gamma_1+\gamma_2)}$; selecting the constant term of $c_d$ leaves that phase in place. The square in §20.6.4.2 uses $(X/2)^{i(\gamma_1+\gamma_2)}$, as suggested by the Stirling phase in §20.6.2.3. Their ratio depends on the pair, so a single common phase cannot reconcile the two displayed sums.

Two further steps enter the subsequent bounds.

1. In §20.6.2.6 the fluctuation is $dS=dN-E(t)\,dt$, where $E(t)=\log(t/(2\pi))/(2\pi)$. In §20.6.4.1 the discrete weights are $m_\rho-E(\gamma)$. For each sufficiently large $N$, Lean exhibits a zero-free interval $(a,b]$ inside $(\max(P,2\pi),T(N))$. Summing the discrete weights there gives zero, whereas the mass of $dS$ is $-\int_a^b E(t)\,dt<0$. An estimate for a particular oscillatory weight would need its own justification.
2. Put $X=N+k$. Substituting the definitions in §§20.6.4.2–3 into the stated recovery formula for $F_k$ gives the following left side minus right side, proved as `gonek_centering_difference`:

$$
\sum_{0<\gamma\le T}m_\rho
  \left[(X/2)^{i\gamma}-X^{\beta-1/2}X^{i\gamma}\right]e^{-u\gamma}.
$$

To test the claimed equality, fix $k=0$ and a positive even $N$ whose cutoff includes the first positive ordinate $\gamma_1$. Multiplication by $e^{u\gamma_1}$ and passage to $u\to\infty$ retains every zero at that ordinate. Lean proves this finite-sum limit. If the discrepancy vanished for all $u>0$, division by $N^{i\gamma_1}$ would give

$$
e^{-i\gamma_1\log 2}\sum_{\Im\rho=\gamma_1}m_\rho
=\sum_{\Im\rho=\gamma_1}m_\rho N^{\beta-1/2}.
$$

The last check is by hand. The right side is positive real. The manuscript's $14<\gamma_1<15$ gives $3\pi<\gamma_1\log 2<4\pi$, so the left side has nonzero imaginary part. This argument allows several zeros at the same ordinate and uses no assumption of simple zeros. The numerical enclosure is used only in this hand check. [First zeta-zero ordinates](https://www-users.cse.umn.edu/~odlyzko/zeta_tables/zeros1)

## Remaining estimate

Both branches in §20.6.4.3 bound $\widehat F_k$. The quantity used for the constant part in §20.6.4.5 is

$$
\sum_{k=2-N}^{N}|\kappa(k)|\int_0^\infty u^{-1/2}|F_k(u)|^2\,du.
$$

What bound gives $o(N)$ for this quantity with the phase, amplitude and centering of $F_k$? The discrepancy above rules out the displayed pointwise equality while leaving the size of the weighted integral open. This step and the other estimates in the table are still necessary for the proposed proof of Theorem 19.8. The project continues to use its existing interface axiom for (19.11).
