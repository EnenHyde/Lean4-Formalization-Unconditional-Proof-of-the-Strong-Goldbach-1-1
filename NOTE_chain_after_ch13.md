# NOTE: logical chain after Ch13, axiom-elimination plan, error log

## 0. Paper (manuscript) logical chain for the last mile

Final theorem (Thm 21.3):
  R(N) = S(N)N/L^2(1+o(1)) + 2V_m/L + C_m/L^2 + E_2,
hence needs Theorem 21.1 (V_m = o(N/L)) and Theorem 21.2 (C_m = o(N)), plus Theorem 13.5 (major arcs) and E_2.

Theorem 21.1 (V_m): six-component decomposition (14.11):
  V_m = V^(1,1) + V^(2,1) + V^(3,1) - sum_i V^(i,2)
  * V^(i,2) = o(N/L): Prop 15.4 (proved in Lean as `Vmin_i2_target`)
  * V^(1,1) = o(N/L): Theorem 15.7 (paper §15.3: spectral -> Laplace-Mellin -> mean pole -> residue cancellation -> contour). Lean: axiom `Vmin_11_o_of_NL`; spectral form proved (`V11_spectral_kappa`).
  * V^(2,1) = o(N/L): Theorem 15.9 (§15.4, spectral route). Lean: axiom `Vmin_21_o_of_NL`; spectral form proved (`V21_spectral_kappa`).
  * V^(3,1) = o(N/L): Theorem 19.6 (§18.2-19.2, sharp truncated Perron + residues). Lean: axiom `Vmin_31_perron_axiom`; R1 = o(N/L) proved (`R1_target`), sharp Perron bridge missing.

Theorem 21.2 (C_m): nine Vaughan components C_m = sum_{i,j} C_m^(i,j):
  * (1,1): kappa total-sum cancellation (Lemma 21.2b) => O(N/P) = o(N).  [Lean ingredients available: `kappa_total_sum_bound` Ch21, `sum_kappa_le` Ch17, `C11_spectral_kappa` Ch16, Lambda_1 mean Ch14b]
  * (1,2),(2,1),(2,2): Perron residue cancellation (s=2/s=1 poles only, no zero residual)
  * (1,3),(3,1): residue cancellation + single zero residual + main term sum_k kappa(k)[(N+k)-psi(N+k)] = o(N) + moment x zero crossing (Prop 21.5a, §21.5)
  * (2,3),(3,2): same x mu_2
  * (3,3): Chapter 20 five-piece (Theorem 20.5)  [Lean: `theorem_20_5` conditional on hB1,hB2,hFive,hC33]
  Lean: axiom `Cmin_o_of_N` (Ch19) covers the whole statement; `C33_o_of_N` covers (3,3).

Chapter 15/16 deferred targets (the "sorries" of Ch15/16):
  * Theorem 15.7  -> `Vmin_11_o_of_NL`
  * Theorem 15.9  -> `Vmin_21_o_of_NL`
  * Lemma 16.2a  (C_m^(1,1) = o(N)) -> `C11_classical_count` currently conditional on `hMajor`; the paper's §21.1 (1,1) row gives a k-domain proof instead (no major-arc input).

## 1. Ordered plan (simplest first, faithful to paper)

P1. Ch16 already extended (this session): L1t, L2t, D11, D21 + Laplace-Mellin instantiations (16.5) for (1,1),(2,1).
P2. Prove the (1,1) row of Theorem 21.2 in Ch21 (paper L3346-3365):
    C_m^(1,1) = sum_k kappa(k)(Lambda_1*Lambda_1)(N+k) = N sum kappa + sum kappa(k)(k-1) + error
      - sum_{|k|<=N} kappa(k) = O(1/P)              [kappa_total_sum_bound, Ch21]
      - sum_{k} kappa(k)(k-1) = -sum_k kappa(k) + sum_k k kappa(k) = -sum kappa  [kappa_even: k*kappa(k) odd]
      - (Lambda_1*Lambda_1)(M) = M - 1 + O(M e^{-cL^{1/8}} L^{O(1)})  [Lemma 15.7a effective error; Ch14b]
      - error <= sum |kappa| * 2N e^{-cL^{1/8}} L^c << N P L^2 e^{-...} = o(N)  [sum_kappa_le]
    => C_m^(1,1) = O(N/P) = o(N), and Lemma 16.2a unconditionally (discharges hMajor).
P3. General Perron/residue toolbox (vertical-line integrals / Mellin-Barnes) needed for:
    V^(1,1), V^(2,1), V^(3,1); and C components (1,2),(2,1),(2,2),(1,3),(3,1),(2,3),(3,2).
    Plan: build in a dedicated module from Fourier inversion (mathlib) / Beta-kernel inversion; then instantiate the paper's four steps.
P4. (3,3) via Chapter 20 five-piece (discharge hB1,hB2,hFive; hC33 is circular -> replace by the conditional theorem's use).
P5. Assemble Theorem 21.1 and 21.2 in Ch21, rewire Ch20b, delete the axioms:
    `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`, `Vmin_31_perron_axiom`, `C33_o_of_N`, `Cmin_o_of_N`.

## 2. Error log (per instruction: count and record Lean errors to avoid repeats)

Session round 3 (Ch16 Type I duality insertion):
  1. PowerShell `Set-Content -Encoding UTF8` writes a BOM; inserting the snippet into the Lean file produced
     "expected token" at the first line. FIX: never insert snippet files directly; strip U+FEFF in Python.
  2. Tactic "No goals to be solved": after `rw [finite_laplace_mellin ...]; congr 1` the goal is already
     closed by definitional unfolding (as in `D33_laplace_mellin`); extra `unfold ... change ... ring` errored.
     FIX: mirror the existing `D33_laplace_mellin` proof (just `congr 1`); do not add redundant tactics.
  3. `lake` invoked without setting the working directory -> "no configuration file ... workspace". 
     FIX: always `Set-Location 'D:\goldbach-ch122-en'` in the same command.
  Count this round: 3 errors (1 BOM, 2 redundant-tactic/goals), 1 wrong-cwd invocation.

## 3. Status

HEAD after this round: `522b184` (Ch16 Type I duality objects, 8723 jobs green).
Backup cadence: every 20 rounds; full build every 40 rounds.
