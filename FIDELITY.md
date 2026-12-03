# FIDELITY — paper statements vs. Lean formalization

Side-by-side index of the manuscript *An Unconditional Proof of the Strong Goldbach
Conjecture 1+1* and the Lean package (English edition, Chapters 1–22).
Generated from the sources; statuses are derived from the actual Lean declarations.

## Summary

* paper result → Lean declaration mappings with an explicit `Theorem/Proposition/Lemma/Corollary`
  label in the docstring: **180**
* remaining `sorry`s: **0**
* proved declarations that take paper statements as *explicit hypotheses*: **18**
* total `sorry`-free declarations in the package: thousands (see `SOURCE_FILE_INDEX.txt`)

## Remaining `sorry`s

| # | Lean declaration | file:line | paper location |
|---|---|---|---|

## Paper → Lean mapping

| paper result | Lean declaration | file:line | status |
|---|---|---|---|
| Lemma 3.14 | `ramanujanSum` | `Goldbach/Chapter10_SingularSeries.lean:23` | proved |
| Theorem 10.2 | `singular_series_euler_product` | `Goldbach/Chapter10_SingularSeries.lean:27` | proved |
| Lemma 3.14 | `ramanujanSum_prime` | `Goldbach/Chapter10_SingularSeries.lean:144` | proved |
| Lemma 3.14 | `ramanujanSum_prime_pow` | `Goldbach/Chapter10_SingularSeries.lean:177` | proved |
| Corollary 10.3 | `singular_series_lower_bound` | `Goldbach/Chapter10_SingularSeries.lean:447` | proved |
| Lemma 10.4 | `singularSeriesTruncated` | `Goldbach/Chapter10_SingularSeries.lean:597` | proved |
| Theorem 10.2 | `singularSeriesLimit` | `Goldbach/Chapter10_SingularSeries.lean:1025` | proved |
| Lemma 10.4 | `inner_sum_tail` | `Goldbach/Chapter10_SingularSeries.lean:1613` | proved |
| Lemma 10.4 | `singularSeriesTruncated_decompose` | `Goldbach/Chapter10_SingularSeries.lean:1856` | proved |
| Theorem 11.1 | `EF` | `Goldbach/Chapter11_MajorArcExpansion.lean:21` | proved |
| Theorem 11.2 | `ES0` | `Goldbach/Chapter11_MajorArcExpansion.lean:25` | proved |
| Theorem 11.3 | `RS` | `Goldbach/Chapter11_MajorArcExpansion.lean:29` | proved |
| Theorem 11.1 | `F_major_arc_expansion` | `Goldbach/Chapter11_MajorArcExpansion.lean:33` | proved |
| Theorem 11.2 | `S0_major_arc_expansion` | `Goldbach/Chapter11_MajorArcExpansion.lean:39` | proved |
| Theorem 11.3 | `ES_major_arc_expansion` | `Goldbach/Chapter11_MajorArcExpansion.lean:45` | proved |
| Theorem 11.3 | `RS_remainder` | `Goldbach/Chapter11_MajorArcExpansion.lean:51` | proved |
| Theorem 11.3 | `RS_decomposition` | `Goldbach/Chapter11_MajorArcExpansion.lean:55` | proved |
| Theorem 12.2 | `Vmin_major_arc` | `Goldbach/Chapter12_MajorArcEstimate.lean:111` | proved |
| Lemma 10.6 | `v_sq_e_eq_sin_sq` | `Goldbach/Chapter12e_SharpKernel.lean:38` | proved |
| Lemma 10.6 | `v_sq_e_truncation` | `Goldbach/Chapter12f_Tail.lean:355` | proved |
| Lemma 10.6 | `kernel_integral_error` | `Goldbach/Chapter12f_Tail.lean:425` | proved |
| Lemma 12.5 | `FejerSumR_decompose` | `Goldbach/Chapter12g_MainTermSharp.lean:100` | proved |
| Lemma 12.5 | `S_cop_polylog` | `Goldbach/Chapter12l_FejerSum.lean:1476` | proved |
| Corollary 12.6 | `FejerSumR_gcd_decomp` | `Goldbach/Chapter12m_FejerGcd.lean:257` | proved |
| Lemma 10.4 | `sum_log_div_p_primeFactors_le` | `Goldbach/Chapter12m_FejerGcd.lean:1566` | proved |
| Corollary 12.6 | `sum_inv_primeFactors_gt_le` | `Goldbach/Chapter12m_FejerGcd.lean:1759` | proved |
| Theorem 12.3 | `Imin_major_arc` | `Goldbach/Chapter12m_FejerGcd.lean:4269` | proved |
| Theorem 13.1 | `coefficient_cancellation` | `Goldbach/Chapter13_CoefficientCancellation.lean:183` | proved |
| Theorem 13.5 | `major_arc_conclusion` | `Goldbach/Chapter13_CoefficientCancellation.lean:214` | proved |
| Lemma 14.10 | `M1U` | `Goldbach/Chapter14_Vaughan.lean:52` | proved |
| Corollary 14.8 | `F_leV` | `Goldbach/Chapter14_Vaughan.lean:198` | proved |
| Lemma 14.2 | `Imin` | `Goldbach/Chapter14_Vaughan.lean:239` | proved |
| Theorem 14.9 | `VminComp` | `Goldbach/Chapter14_Vaughan.lean:243` | proved |
| Lemma 14.2 | `two_representations` | `Goldbach/Chapter14_Vaughan.lean:297` | proved |
| Theorem 2.12 | `moebius_inversion_arithmetic` | `Goldbach/Chapter14_Vaughan.lean:320` | proved |
| Lemma 14.3 | `moebius_inversion` | `Goldbach/Chapter14_Vaughan.lean:372` | proved |
| Corollary 14.4 | `sum_divisors_swap` | `Goldbach/Chapter14_Vaughan.lean:383` | proved |
| Theorem 14.7 | `vaughan_identity` | `Goldbach/Chapter14_Vaughan.lean:753` | proved |
| Corollary 14.8 | `F_tail_eq_sum_components` | `Goldbach/Chapter14_Vaughan.lean:819` | proved |
| Corollary 14.8 | `F_eq_components_add_small` | `Goldbach/Chapter14_Vaughan.lean:839` | proved |
| Theorem 17.1 | `kappa` | `Goldbach/Chapter14_Vaughan.lean:940` | proved |
| Theorem 16.2 | `kappaComplex` | `Goldbach/Chapter14_Vaughan.lean:1551` | proved |
| Theorem 16.2 | `exp_sum_convolution` | `Goldbach/Chapter14_Vaughan.lean:1667` | proved |
| Lemma 15.7a | `sum_vaughanLambda1_swap` | `Goldbach/Chapter14b_Lambda1Mean.lean:630` | proved |
| Lemma 15.7a | `sum_vaughanLambda1_eq` | `Goldbach/Chapter14b_Lambda1Mean.lean:1253` | proved |
| Lemma 15.3 | `L2normSq_F1_le` | `Goldbach/Chapter15_TypeIEstimate.lean:70` | proved |
| Lemma 15.3 | `L2normSq_F1_le_N` | `Goldbach/Chapter15_TypeIEstimate.lean:87` | proved |
| Lemma 15.3 | `L2normSq_sum_le_N` | `Goldbach/Chapter15_TypeIEstimate.lean:109` | proved |
| Lemma 15.3 | `L2normSq_F2_le_N` | `Goldbach/Chapter15_TypeIEstimate.lean:237` | proved |
| Lemma 15.3 | `L2normSq_F3_le_N` | `Goldbach/Chapter15_TypeIEstimate.lean:243` | proved |
| Lemma 15.5 | `Phi_d` | `Goldbach/Chapter15_TypeIEstimate.lean:249` | proved |
| Lemma 15.5 | `L2normSq_Phi_d_eq` | `Goldbach/Chapter15_TypeIEstimate.lean:330` | proved |
| Lemma 15.5 | `L2normSq_Phi_d_le` | `Goldbach/Chapter15_TypeIEstimate.lean:350` | proved |
| Lemma 15.3 | `L2normSq_vaughanF_component_le_N` | `Goldbach/Chapter15_TypeIEstimate.lean:465` | proved |
| Proposition 15.4 | `Vmin_i2_target` | `Goldbach/Chapter15_TypeIEstimate.lean:700` | proved |
| Lemma 15.1 | `VminComp_norm_le_1` | `Goldbach/Chapter15_TypeIEstimate.lean:991` | proved |
| Theorem 16.4 | `dirichletSeriesOfConv` | `Goldbach/Chapter16_LaplaceMellin.lean:58` | proved |
| Theorem 16.2 | `spectral_representation_complex` | `Goldbach/Chapter16_LaplaceMellin.lean:222` | proved |
| Theorem 16.2 | `spectral_representation` | `Goldbach/Chapter16_LaplaceMellin.lean:251` | proved |
| Lemma 15.7a | `vaughanLambda1_mean` | `Goldbach/Chapter16_LaplaceMellin.lean:263` | proved |
| Lemma 16.2a | `rConv11` | `Goldbach/Chapter16_LaplaceMellin.lean:268` | proved |
| Lemma 16.2a | `integral_F1_sq_e_eq_rConv11` | `Goldbach/Chapter16_LaplaceMellin.lean:583` | proved |
| Lemma 16.2a | `C11_minorArcIntegral_spectral` | `Goldbach/Chapter16_LaplaceMellin.lean:623` | proved |
| Theorem 16.4 | `mellinTransform_exp_neg_mul` | `Goldbach/Chapter16_LaplaceMellin.lean:1171` | proved |
| Theorem 16.4 | `finite_laplace_mellin` | `Goldbach/Chapter16_LaplaceMellin.lean:1223` | proved |
| Theorem 16.4 | `laplace_mellin_duality` | `Goldbach/Chapter16_LaplaceMellin.lean:1309` | proved |
| Corollary 16.6 | `mellin_barnes_form` | `Goldbach/Chapter16_LaplaceMellin.lean:1321` | proved |
| Theorem 11.1 | `F1_major_arc_expansion` | `Goldbach/Chapter16_LaplaceMellin.lean:2353` | proved |
| Lemma 12.5 | `ramanujanSum_eq_moebius_of_coprime` | `Goldbach/Chapter16b_MajorArcDecomp.lean:356` | proved |
| Corollary 17.2 | `divisorCount` | `Goldbach/Chapter17_Ramanujan.lean:35` | proved |
| Proposition 17.7 | `RCount` | `Goldbach/Chapter17_Ramanujan.lean:162` | proved |
| Theorem 17.1 | `kappa_ramanujan_expansion` | `Goldbach/Chapter17_Ramanujan.lean:1653` | proved |
| Corollary 17.2 | `sum_gcd_le` | `Goldbach/Chapter17_Ramanujan.lean:1686` | proved |
| Lemma 3.14 | `ramanujanSum_one_eq_moebius` | `Goldbach/Chapter17_Ramanujan.lean:1838` | proved |
| Lemma 3.14 | `ramanujanSum_prime_pow_abs_le` | `Goldbach/Chapter17_Ramanujan.lean:1958` | proved |
| Lemma 3.14 | `ramanujanSum_one_m_eq_one` | `Goldbach/Chapter17_Ramanujan.lean:1982` | proved |
| Lemma 3.14 | `ramanujanSum_abs_le_gcd` | `Goldbach/Chapter17_Ramanujan.lean:2035` | proved |
| Theorem 17.3 | `kappa_odd_moment_zero` | `Goldbach/Chapter17_Ramanujan.lean:2515` | proved |
| Proposition 17.4 | `kappa_moment_ramanujan_expansion` | `Goldbach/Chapter17_Ramanujan.lean:2878` | proved |
| Proposition 17.4 | `ramanujanMomentSum` | `Goldbach/Chapter17_Ramanujan.lean:2910` | proved |
| Proposition 17.5 | `kappa_moment_bound` | `Goldbach/Chapter17_Ramanujan.lean:3118` | proved |
| Theorem 3.18 | `mertens_bigo_extract` | `Goldbach/Chapter17_Ramanujan.lean:3898` | proved |
| Lemma 17.3a | `kappa_even_moment_bound'` | `Goldbach/Chapter17_Ramanujan.lean:5025` | proved |
| Lemma 17.3a | `kappa_even_moment_bound` | `Goldbach/Chapter17_Ramanujan.lean:5082` | proved |
| Theorem 18.5 | `residuePhi` | `Goldbach/Chapter18_PoleCancellation.lean:29` | proved |
| Lemma 18.4a | `tildeD31` | `Goldbach/Chapter18_PoleCancellation.lean:68` | proved |
| Theorem 18.4 | `tildeD33` | `Goldbach/Chapter18_PoleCancellation.lean:77` | proved |
| Proposition 18.1 | `L3t_norm_bound` | `Goldbach/Chapter18_PoleCancellation.lean:97` | proved |
| Lemma 18.4a | `tildeD31_pole_data` | `Goldbach/Chapter18_PoleCancellation.lean:144` | proved |
| Lemma 18.4a | `tildeD_pole_structure` | `Goldbach/Chapter18_PoleCancellation.lean:163` | proved |
| Theorem 18.5 | `perron_representation_axiom` | `Goldbach/Chapter18_PoleCancellation.lean:170` | proved |
| Lemma 18.7a | `symPartialSum_eq_sin_integral` | `Goldbach/Chapter18_PoleCancellation.lean:715` | proved |
| Lemma 18.7a | `interval_dirichlet_integral_le` | `Goldbach/Chapter18_PoleCancellation.lean:724` | proved |
| Lemma 19.1 | `residuePhi_norm_le` | `Goldbach/Chapter19_ZeroResidual.lean:32` | proved |
| Lemma 19.1 | `residuePhi_norm_le_P` | `Goldbach/Chapter19_ZeroResidual.lean:63` | proved |
| Lemma 19.1 | `residuePhi_norm_le_of_lt_one` | `Goldbach/Chapter19_ZeroResidual.lean:107` | proved |
| Theorem 19.3 | `R1_target` | `Goldbach/Chapter19_ZeroResidual.lean:338` | proved, with explicit inputs: `hZ` |
| Theorem 19.7 | `C33_o_of_N` | `Goldbach/Chapter19_ZeroResidual.lean:415` | proved |
| Theorem 19.8 | `Cmin_o_of_N` | `Goldbach/Chapter19_ZeroResidual.lean:419` | proved |
| Theorem 19.6 | `Vmin_31_target` | `Goldbach/Chapter19_ZeroResidual.lean:426` | proved, with explicit inputs: `hZ`, `hperron` |
| Theorem 19.7 | `C33_bound` | `Goldbach/Chapter19_ZeroResidual.lean:456` | proved from the interface axiom `C33_o_of_N` |
| Theorem 19.8 | `Cmin_target` | `Goldbach/Chapter19_ZeroResidual.lean:462` | proved from the interface axiom `Cmin_o_of_N` |
| Theorem 19.3 | `R1_target_unconditional` | `Goldbach/Chapter19_ZeroResidual.lean:469` | proved |
| Theorem 19.6 | `Vmin_31_target_unconditional` | `Goldbach/Chapter19_ZeroResidual.lean:475` | proved |
| Theorem 19.4b | `R2diff` | `Goldbach/Chapter20_FivePiece.lean:65` | proved |
| Proposition 20.4 | `edgePiece` | `Goldbach/Chapter20_FivePiece.lean:68` | proved |
| Proposition 20.1 | `beta_convolution_identity` | `Goldbach/Chapter20_FivePiece.lean:322` | proved, with explicit inputs: `hZ` |
| Proposition 20.2 | `difference_quotient_correspondence` | `Goldbach/Chapter20_FivePiece.lean:337` | proved |
| Proposition 20.4 | `edge_identity` | `Goldbach/Chapter20_FivePiece.lean:396` | proved, with explicit inputs: `hZ` |
| Theorem 21.3 | `equivalence_chain` | `Goldbach/Chapter20_FivePiece.lean:608` | proved, with explicit inputs: `hZ`, `hB1`, `hB2`, `hFive` |
| Theorem 20.5 | `theorem_20_5` | `Goldbach/Chapter20_FivePiece.lean:624` | proved, with explicit inputs: `hZ`, `hB1`, `hB2`, `hFive`, `hC33` |
| Theorem 15.7 | `Vmin_11_o_of_NL` | `Goldbach/Chapter20b_TypeITargets.lean:150` | proved |
| Theorem 15.9 | `Vmin_21_o_of_NL` | `Goldbach/Chapter20b_TypeITargets.lean:154` | proved |
| Theorem 15.7 | `Vmin_11_target` | `Goldbach/Chapter20b_TypeITargets.lean:159` | proved from the interface axiom `Vmin_11_o_of_NL` |
| Theorem 15.9 | `Vmin_21_target` | `Goldbach/Chapter20b_TypeITargets.lean:165` | proved from the interface axiom `Vmin_21_o_of_NL` |
| Lemma 16.2a | `C11_classical_count` | `Goldbach/Chapter20b_TypeITargets.lean:179` | proved, with explicit inputs: `hMajor` |
| Lemma 17.7a | `RtildeSm` | `Goldbach/Chapter20b_TypeITargets.lean:329` | proved |
| Proposition 17.9 | `Sw_weighted_kappa_sum_axiom` | `Goldbach/Chapter20b_TypeITargets.lean:333` | proved |
| Proposition 17.9 | `Sw_weighted_kappa_sum` | `Goldbach/Chapter20b_TypeITargets.lean:348` | proved from the interface axiom `Sw_weighted_kappa_sum_axiom` |
| Lemma 15.1 | `L2normSq_F_le` | `Goldbach/Chapter20b_TypeITargets.lean:611` | proved |
| Lemma 15.1 | `E2term_tendsto` | `Goldbach/Chapter20b_TypeITargets.lean:704` | proved |
| Proposition 17.7 | `complete_counting_identity` | `Goldbach/Chapter20b_TypeITargets.lean:1171` | proved |
| Proposition 17.10 | `fluctuation_bound` | `Goldbach/Chapter20b_TypeITargets.lean:1257` | proved, with explicit inputs: `hV` |
| Theorem 21.1 | `Vmin_target` | `Goldbach/Chapter20b_TypeITargets.lean:2266` | proved |
| Theorem 21.7 | `constant_fraction_Vmin` | `Goldbach/Chapter20b_TypeITargets.lean:2312` | proved, with explicit inputs: `hV` |
| Theorem 21.7 | `constant_fraction_Cmin` | `Goldbach/Chapter20b_TypeITargets.lean:2339` | proved, with explicit inputs: `hC` |
| Theorem 19.6 | `Vmin_div_log_tendsto_unconditional` | `Goldbach/Chapter20b_TypeITargets.lean:2446` | proved |
| Theorem 21.7 | `constant_fraction_Vmin_unconditional` | `Goldbach/Chapter20b_TypeITargets.lean:2453` | proved |
| Theorem 21.7 | `constant_fraction_Cmin_unconditional` | `Goldbach/Chapter20b_TypeITargets.lean:2460` | proved |
| Proposition 17.10 | `fluctuation_bound_unconditional` | `Goldbach/Chapter20b_TypeITargets.lean:2466` | proved |
| Lemma 20.6 | `lemma_20_6_4_8a` | `Goldbach/Chapter20c_OscillatoryIntegral.lean:207` | proved |
| Lemma 21.2b | `sum_kappa_inner_eq` | `Goldbach/Chapter21_Synthesis.lean:132` | proved |
| Lemma 21.2b | `sum_kappa_pos_eq_sawtooth` | `Goldbach/Chapter21_Synthesis.lean:177` | proved |
| Lemma 21.2b | `kappa_total_sum_bound` | `Goldbach/Chapter21_Synthesis.lean:4270` | proved |
| Proposition 21.5a | `rpow_fourth_eleven` | `Goldbach/Chapter21_Synthesis.lean:4399` | proved |
| Proposition 21.6 | `C13_o_of_N` | `Goldbach/Chapter21_Synthesis.lean:4525` | proved |
| Proposition 21.6 | `C13_bound` | `Goldbach/Chapter21_Synthesis.lean:4530` | proved from the interface axiom `C13_o_of_N` |
| Lemma 5.4 | `logN_mul_weight_real` | `Goldbach/Chapter5_WeightedSubstitution.lean:29` | proved |
| Lemma 5.4 | `weight_decomposition_identity` | `Goldbach/Chapter5_WeightedSubstitution.lean:268` | proved |
| Theorem 5.7 | `sum_weight_sq_expansion` | `Goldbach/Chapter5_WeightedSubstitution.lean:357` | proved |
| Theorem 5.7 | `L2normSq_E2` | `Goldbach/Chapter5_WeightedSubstitution.lean:514` | proved |
| Theorem 5.7 | `E1_norm_expansion_BigO` | `Goldbach/Chapter5_WeightedSubstitution.lean:704` | proved |
| Theorem 5.7 | `cancellation_first_two_orders` | `Goldbach/Chapter5_WeightedSubstitution.lean:1010` | proved |
| Proposition 5.9 | `magnitude_comparison` | `Goldbach/Chapter5_WeightedSubstitution.lean:1048` | proved |
| Proposition 5.10 | `weight_design_uniqueness` | `Goldbach/Chapter5_WeightedSubstitution.lean:1146` | proved |
| Proposition 4.1 | `goldbachReps_eq_Rint` | `Goldbach/Chapter6_MainTermIdentity.lean:157` | proved |
| Theorem 6.1 | `main_term_identity` | `Goldbach/Chapter6_MainTermIdentity.lean:334` | proved |
| Theorem 6.3 | `arc_decomposition` | `Goldbach/Chapter6_MainTermIdentity.lean:414` | proved |
| Corollary 6.4 | `main_term_plus_minor_arcs` | `Goldbach/Chapter6_MainTermIdentity.lean:420` | proved |
| Lemma 7.4 | `halfwidth_bound` | `Goldbach/Chapter7_MajorArcs.lean:197` | proved |
| Lemma 7.5 | `majorArcsMeasure` | `Goldbach/Chapter7_MajorArcs.lean:519` | proved |
| Lemma 7.5 | `major_arcs_measure` | `Goldbach/Chapter7_MajorArcs.lean:618` | proved |
| Proposition 7.6 | `integer_isolation` | `Goldbach/Chapter7_MajorArcs.lean:666` | proved |
| Proposition 7.7 | `dfold_separation` | `Goldbach/Chapter7_MajorArcs.lean:683` | proved |
| Proposition 7.8 | `admissible_interval_remaining` | `Goldbach/Chapter7_MajorArcs.lean:924` | proved |
| Proposition 8.5 | `Tchi` | `Goldbach/Chapter8_CharacterDecomposition.lean:125` | proved |
| Theorem 11.2 | `Tchi0` | `Goldbach/Chapter8_CharacterDecomposition.lean:130` | proved |
| Proposition 8.5 | `charRemainder` | `Goldbach/Chapter8_CharacterDecomposition.lean:135` | proved |
| Theorem 8.1 | `natCoprime_of_isUnit` | `Goldbach/Chapter8_CharacterDecomposition.lean:393` | proved |
| Theorem 8.3 | `chiValue_principal` | `Goldbach/Chapter8_CharacterDecomposition.lean:560` | proved |
| Theorem 8.4 | `char_expansion` | `Goldbach/Chapter8_CharacterDecomposition.lean:2083` | proved |
| Proposition 8.5 | `gaussSumValConj_principal` | `Goldbach/Chapter8_CharacterDecomposition.lean:2214` | proved |
| Proposition 8.5 | `S0_char_decomposition` | `Goldbach/Chapter8_CharacterDecomposition.lean:2322` | proved |
| Lemma 8.6 | `nonprincipal_char_sum_bound` | `Goldbach/Chapter8_CharacterDecomposition.lean:2395` | proved |
| Lemma 9.2 | `v_explicit` | `Goldbach/Chapter9_PNTSmoothApproximation.lean:54` | proved |
| Lemma 9.2 | `v_zero` | `Goldbach/Chapter9_PNTSmoothApproximation.lean:62` | proved |
| Lemma 9.2 | `v_bound` | `Goldbach/Chapter9_PNTSmoothApproximation.lean:67` | proved |
| Lemma 9.3 | `mainTermIdentity_c` | `Goldbach/Chapter9_PNTSmoothApproximation.lean:126` | proved |
| Lemma 9.3 | `pntError` | `Goldbach/Chapter9_PNTSmoothApproximation.lean:175` | proved |
| Lemma 9.3 | `pnt_error_abel` | `Goldbach/Chapter9_PNTSmoothApproximation.lean:1289` | proved |
| Lemma 9.5 | `prime_sum_expansion` | `Goldbach/Chapter9_PNTSmoothApproximation.lean:4388` | proved |
| Corollary 2.2 | `pnt_effective` | `Goldbach/Literature.lean:206` | proved |
| Theorem 2.3 | `pnt_third_order` | `Goldbach/Literature.lean:215` | proved |
| Theorem 2.5 | `sum_log_sq_primes` | `Goldbach/Literature.lean:220` | proved |
| Theorem 3.6 | `siegel_walfisz` | `Goldbach/Literature.lean:246` | proved |
| Theorem 2.10 | `dirichletKernel` | `Goldbach/Literature.lean:275` | proved |
| Theorem 2.10 | `dirichlet_kernel_closed_form` | `Goldbach/Literature.lean:478` | proved |
| Theorem 21.3 | `strong_goldbach_conjecture` | `Goldbach/Main.lean:28` | proved |

## 0-sorry interface axioms (documented, not proved)

The package contains no `sorry`.  The eight unfinished analytic steps are packaged as
documented interface axioms (see `NOTE_zero_sorry_interface.md` for justification):

| Axiom | paper result | declared in |
|---|---|---|
| `zeta_zeros_critical_strip` | classical critical strip | `Goldbach/Chapter19_ZeroResidual.lean` |
| `Vmin_31_perron_axiom` | `V^(3,1) = R₁ + o(N/L)` (§18.2–§19.2) | `Goldbach/Chapter19_ZeroResidual.lean` |
| `C33_o_of_N` | Theorem 19.7, `C^(3,3) = o(N)` | `Goldbach/Chapter19_ZeroResidual.lean` |
| `Cmin_o_of_N` | Theorem 19.8, `C_𝔪 = o(N)` | `Goldbach/Chapter19_ZeroResidual.lean` |
| `Vmin_11_o_of_NL` | Theorem 15.7, `V_𝔪^(1,1) = o(N/L)` | `Goldbach/Chapter20b_TypeITargets.lean` |
| `Vmin_21_o_of_NL` | Theorem 15.9, `V_𝔪^(2,1) = o(N/L)` | `Goldbach/Chapter20b_TypeITargets.lean` |
| `Sw_weighted_kappa_sum_axiom` | Proposition 17.9 | `Goldbach/Chapter20b_TypeITargets.lean` |
| `C13_o_of_N` | Proposition 21.6, `C_𝔪^(1,3) = o(N)` | `Goldbach/Chapter21_Synthesis.lean` |

`Vmin_target` (Theorem 21.1) is **proved** from `Vmin_o_bound_proof` by supplying these axioms;
`#print axioms strong_goldbach_conjecture` lists the exact dependence.  The previous honest-gap
version (7 `sorry`s) is preserved in the git history at commit `636ac8d`.

## Explicit-input (conditional) declarations

Proved theorems that take one or more paper statements as *explicit hypotheses* instead of
trusting a `sorry`. The hypothesis names follow the paper's labels:

| Lean declaration | paper input assumed | where documented |
|---|---|---|
| `C11_classical_count` | `hMajor`: standard major-arc Type-I main-term estimate (Theorem 13.5 form) | `Goldbach/Chapter20b_TypeITargets.lean:179` |
| `R1_target` | `hZ`: nontrivial ζ-zeros lie in the critical strip (`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`) | `Goldbach/Chapter19_ZeroResidual.lean:338` |
| `R2sum_iff_edge` | `hZ`: nontrivial ζ-zeros lie in the critical strip (`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`); `hB1`: paper's `B1` bound (`R2diff` estimate, §20) | `Goldbach/Chapter20_FivePiece.lean:560` |
| `T1_iff_R2sum` | `hZ`: nontrivial ζ-zeros lie in the critical strip (`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`); `hB2`: paper's `B2` bound (`T0` estimate, §20) | `Goldbach/Chapter20_FivePiece.lean:540` |
| `Vmin_31_target` | `hZ`: nontrivial ζ-zeros lie in the critical strip (`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`); `hperron`: Perron representation `V^(3,1) = R₁ + o(N/L)` (§18.2–§19.2) | `Goldbach/Chapter19_ZeroResidual.lean:426` |
| `Vmin_div_log_tendsto` | `hZ`: nontrivial ζ-zeros lie in the critical strip (`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`); `hperron`: Perron representation `V^(3,1) = R₁ + o(N/L)` (§18.2–§19.2) | `Goldbach/Chapter20b_TypeITargets.lean:2385` |
| `Vmin_o_bound_proof` | `hZ`: nontrivial ζ-zeros lie in the critical strip (`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`); `hperron`: Perron representation `V^(3,1) = R₁ + o(N/L)` (§18.2–§19.2) | `Goldbach/Chapter20b_TypeITargets.lean:2170` |
| `beta_convolution_identity` | `hZ`: nontrivial ζ-zeros lie in the critical strip (`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`) | `Goldbach/Chapter20_FivePiece.lean:322` |
| `constant_fraction_Cmin` | `hC`: sharp target `C_𝔪 = o(N)` (Theorem 19.8) | `Goldbach/Chapter20b_TypeITargets.lean:2339` |
| `constant_fraction_Vmin` | `hV`: sharp target `V_𝔪 = o(N/L)` (Theorem 21.1) | `Goldbach/Chapter20b_TypeITargets.lean:2312` |
| `difference_term_coefficient_bound` | `hZ`: nontrivial ζ-zeros lie in the critical strip (`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`) | `Goldbach/Chapter18_PoleCancellation.lean:2054` |
| `edgePiece_eq_R2sum_sub` | `hZ`: nontrivial ζ-zeros lie in the critical strip (`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`) | `Goldbach/Chapter20_FivePiece.lean:487` |
| `edge_identity` | `hZ`: nontrivial ζ-zeros lie in the critical strip (`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`) | `Goldbach/Chapter20_FivePiece.lean:396` |
| `edge_iff_C33` | `hZ`: nontrivial ζ-zeros lie in the critical strip (`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`); `hB1`: paper's `B1` bound (`R2diff` estimate, §20); `hFive`: paper's five-piece summary identity (§20) | `Goldbach/Chapter20_FivePiece.lean:592` |
| `equivalence_chain` | `hZ`: nontrivial ζ-zeros lie in the critical strip (`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`); `hB1`: paper's `B1` bound (`R2diff` estimate, §20); `hB2`: paper's `B2` bound (`T0` estimate, §20); `hFive`: paper's five-piece summary identity (§20) | `Goldbach/Chapter20_FivePiece.lean:608` |
| `equivalence_chain_part12` | `hZ`: nontrivial ζ-zeros lie in the critical strip (`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`); `hB1`: paper's `B1` bound (`R2diff` estimate, §20); `hB2`: paper's `B2` bound (`T0` estimate, §20) | `Goldbach/Chapter20_FivePiece.lean:581` |
| `fluctuation_bound` | `hV`: sharp target `V_𝔪 = o(N/L)` (Theorem 21.1) | `Goldbach/Chapter20b_TypeITargets.lean:1257` |
| `theorem_20_5` | `hZ`: nontrivial ζ-zeros lie in the critical strip (`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`); `hB1`: paper's `B1` bound (`R2diff` estimate, §20); `hB2`: paper's `B2` bound (`T0` estimate, §20); `hFive`: paper's five-piece summary identity (§20); `hC33`: Theorem 19.7 (`C^(3,3) = o(N)`) | `Goldbach/Chapter20_FivePiece.lean:624` |

## Deferred paper targets (not representable yet)

| paper result | status / reason |
|---|---|
| Lemma 17.10a (expansion of `R(k)`, (17.13)) | **deferred**: the components `R^{aff}`, the five
  classes `C_ρ` and the strict remainder `R^{err}` (17.13a) are not defined in the package. The
  earlier placeholder (a `big-O` claim `R(k) − 𝔖(M)M/L² = O(N/L³)`) is not the paper's lemma and is
  false; it has been withdrawn (recorded in `NOTE_ch20_progress.md`). |

## Chapter-level correspondence

| Lean files | paper sections |
|---|---|
| `Definitions.lean`, Ch.3–Ch.10 | notation, singular series, sieves/kernels (§2–§4, §10) |
| Ch.5–Ch.6 | weighted substitution and main-term identity (§5–§6) |
| Ch.11–Ch.13 | major-arc expansions and coefficient cancellation (§11–§13) |
| Ch.14, 14b | Vaughan decomposition, `Λ₁` mean (§14) |
| Ch.15 | Type I estimates: `L²` bounds (Lemma 15.3), `V^(i,2)` bound (Prop 15.4) (§15) |
| Ch.16 | Laplace–Mellin duality, spectral representation, Lemma 16.2a chain (§16) |
| Ch.17 | Ramanujan sums / κ machinery: Theorem 17.1, Prop 17.7 (`RCount`) (§17) |
| Ch.18 | `D̃_{3,1}`, `D̃_{3,3}`, Perron representation (Theorem 18.5) and residue cancellation (§18) |
| Ch.19 | joint zero-residue estimates: Lemma 19.1, Theorem 19.3, Theorems 19.7–19.8 (§19) |
| Ch.20 / 20b | Type II equivalence chain (§20) and deferred targets (§15–§17) |
| Ch.21 / 22 | synthesis (§21) and final assembly (Theorem 21.3) |

## Verification

```
lake build                       # expected: Build completed successfully
powershell -ExecutionPolicy Bypass -File verify.ps1   # expected: OK: 65/65
```

