import Goldbach.PerronLogMellinCoefficient

open Complex MeasureTheory intervalIntegral Filter Set
open scoped BigOperators Topology

noncomputable section

noncomputable def logMellinDerivativeReal (N : ℕ) (j : ℝ) (s : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..Real.log (N : ℝ),
    Complex.exp (-(s + (j : ℂ) - 1) * (u : ℂ))

lemma logMellinDerivativeReal_eq_div (N : ℕ) (hN : 1 ≤ N) (j : ℝ) {s : ℂ}
    (hs : s + (j : ℂ) - 1 ≠ 0) :
    logMellinDerivativeReal N j s =
      (1 - (N : ℂ) ^ ((1 : ℂ) - s - (j : ℂ))) / (s + (j : ℂ) - 1) := by
  unfold logMellinDerivativeReal
  have hc : -(s + (j : ℂ) - 1) ≠ 0 := neg_ne_zero.mpr hs
  rw [integral_exp_mul_complex hc]
  have hexp : Complex.exp (-(s + (j : ℂ) - 1) * (Real.log (N : ℝ) : ℂ)) =
      (N : ℂ) ^ ((1 : ℂ) - s - (j : ℂ)) := by
    convert exp_neg_mul_log_natCast N hN (s + (j : ℂ) - 1) using 1
    ring
  rw [hexp]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring

noncomputable def logMellinDerivativePerronVertReal (N M : ℕ) (j : ℝ) (c T : ℝ) : ℂ :=
  I * ∫ t : ℝ in (-T)..T,
    perronNum (M : ℝ) (((1 : ℝ) - j + c) + t * I) *
      logMellinDerivativeReal N j (((1 : ℝ) - j + c) + t * I)

lemma logMellinDerivativePerronVertReal_eq (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (j : ℝ) {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    logMellinDerivativePerronVertReal N M j c T =
      perronVertAt (M : ℝ) (1 - j) c T -
        (N : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) *
          perronVertAt ((M : ℝ) / (N : ℝ)) (1 - j) c T := by
  have hNpos : 0 < N := by omega
  have hMpos : 0 < M := by omega
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hden : ∀ t : ℝ,
      (((1 : ℝ) - j + c) + t * I : ℂ) + (j : ℂ) - 1 ≠ 0 := by
    intro t heq
    have hre := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_re] at hre
    norm_num at hre
    ring_nf at hre
    exact hc hre
  have hpow : ∀ t : ℝ,
      (N : ℂ) ^ ((1 : ℂ) -
        ((((1 : ℝ) - j + c) + t * I : ℂ)) - (j : ℂ)) =
          (N : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) *
            perronNum (1 / (N : ℝ)) (((1 : ℝ) - j + c) + t * I) := by
    intro t
    have hexp : (1 : ℂ) - ((((1 : ℝ) - j + c) + t * I : ℂ)) - (j : ℂ) =
          (((1 - j : ℝ) : ℝ) : ℂ) - (((1 : ℝ) - j + c) + t * I : ℂ) := by
      push_cast
      ring
    rw [hexp, Complex.cpow_sub _ _ hN0]
    have hneg : ((N : ℂ) ^ (((((1 : ℝ) - j + c) + t * I : ℂ))))⁻¹ =
        perronNum (1 / (N : ℝ)) (((1 : ℝ) - j + c) + t * I) := by
      have hlogN : Complex.log (N : ℂ) = (Real.log (N : ℝ) : ℂ) := by
        have h := (Complex.ofReal_log
          (by exact_mod_cast hNpos.le : (0 : ℝ) ≤ (N : ℝ))).symm
        norm_cast at h
      rw [Complex.cpow_def_of_ne_zero hN0, hlogN]
      unfold perronNum
      rw [one_div, Real.log_inv]
      simp only [Complex.ofReal_neg, mul_neg, Complex.exp_neg]
      congr 1
      ring
    rw [div_eq_mul_inv, hneg]
  have hprod : ∀ t : ℝ,
      perronNum (M : ℝ) (((1 : ℝ) - j + c) + t * I) *
          perronNum (1 / (N : ℝ)) (((1 : ℝ) - j + c) + t * I) =
        perronNum ((M : ℝ) / (N : ℝ)) (((1 : ℝ) - j + c) + t * I) := by
    intro t
    unfold perronNum
    rw [← Complex.exp_add]
    congr 1
    have hlog : Real.log ((M : ℝ) / (N : ℝ)) =
        Real.log (M : ℝ) - Real.log (N : ℝ) :=
      Real.log_div (by exact_mod_cast hMpos.ne') (by exact_mod_cast hNpos.ne')
    rw [hlog, Complex.ofReal_sub, one_div, Real.log_inv]
    push_cast
    ring
  unfold logMellinDerivativePerronVertReal perronVertAt
  calc
    I * (∫ t : ℝ in (-T)..T,
        perronNum (M : ℝ) (((1 : ℝ) - j + c) + t * I) *
          logMellinDerivativeReal N j (((1 : ℝ) - j + c) + t * I)) =
        I * (∫ t : ℝ in (-T)..T,
          (perronNum (M : ℝ) (((1 : ℝ) - j + c) + t * I) / ((c : ℂ) + t * I) -
            (N : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) *
              (perronNum ((M : ℝ) / (N : ℝ))
                (((1 : ℝ) - j + c) + t * I) / ((c : ℂ) + t * I)))) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [logMellinDerivativeReal_eq_div N hN j (hden t), hpow t]
      have hs : (((1 : ℝ) - j + c) + t * I : ℂ) + (j : ℂ) - 1 =
          (c : ℂ) + t * I := by
        push_cast
        ring
      rw [hs, ← hprod t]
      ring
    _ = I * ((∫ t : ℝ in (-T)..T,
          perronNum (M : ℝ) (((1 : ℝ) - j + c) + t * I) / ((c : ℂ) + t * I)) -
        ∫ t : ℝ in (-T)..T,
          (N : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) *
            (perronNum ((M : ℝ) / (N : ℝ))
              (((1 : ℝ) - j + c) + t * I) / ((c : ℂ) + t * I))) := by
      rw [intervalIntegral.integral_sub]
      · have hden0 : ∀ t : ℝ, (c : ℂ) + t * I ≠ 0 := by
          intro t heq
          have hre := congrArg Complex.re heq
          exact hc (by simpa using hre)
        have hcont : Continuous (fun t : ℝ =>
            perronNum (M : ℝ) (((1 : ℝ) - j + c) + t * I) / ((c : ℂ) + t * I)) := by
          unfold perronNum
          apply Continuous.div₀
          · exact Complex.continuous_exp.comp (by fun_prop)
          · fun_prop
          · exact hden0
        exact hcont.intervalIntegrable _ _
      · have hden0 : ∀ t : ℝ, (c : ℂ) + t * I ≠ 0 := by
          intro t heq
          have hre := congrArg Complex.re heq
          exact hc (by simpa using hre)
        have hcont : Continuous (fun t : ℝ =>
            (N : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) *
              (perronNum ((M : ℝ) / (N : ℝ))
                (((1 : ℝ) - j + c) + t * I) / ((c : ℂ) + t * I))) := by
          unfold perronNum
          apply Continuous.mul continuous_const
          apply Continuous.div₀
          · exact Complex.continuous_exp.comp (by fun_prop)
          · fun_prop
          · exact hden0
        exact hcont.intervalIntegrable _ _
    _ = (I * ∫ t : ℝ in (-T)..T,
          perronNum (M : ℝ) (((1 : ℝ) - j + c) + t * I) / ((c : ℂ) + t * I)) -
        (N : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) *
          (I * ∫ t : ℝ in (-T)..T,
            perronNum ((M : ℝ) / (N : ℝ))
              (((1 : ℝ) - j + c) + t * I) / ((c : ℂ) + t * I)) := by
      rw [intervalIntegral.integral_const_mul]
      norm_cast
      ring
  norm_cast

lemma tendsto_logMellinDerivativePerronVertReal (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (j : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => logMellinDerivativePerronVertReal N M j c T) atTop
      (𝓝 ((2 * Real.pi * Complex.I : ℂ) *
        (((M : ℝ) : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) *
          (perronEndpointWeight (M : ℝ) - perronEndpointWeight ((M : ℝ) / (N : ℝ)))))) := by
  have hNpos : 0 < N := by omega
  have hMpos : 0 < M := by omega
  have hMN : 0 < (M : ℝ) / (N : ℝ) := by positivity
  simp_rw [logMellinDerivativePerronVertReal_eq N M hN hM j hc.ne']
  have hfirst := tendsto_perronVertAt (M : ℝ) (1 - j) c
    (by exact_mod_cast hMpos) hc
  have hsecond := tendsto_perronVertAt ((M : ℝ) / (N : ℝ)) (1 - j) c hMN hc
  have hsecond' := hsecond.const_mul
    ((N : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ))
  simp only [Complex.ofReal_natCast] at hfirst
  convert hfirst.sub hsecond' using 1
  congr 1
  have hprod : (N : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) *
      ((↑((M : ℝ) / (N : ℝ)) : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ)) =
      (↑(M : ℝ) : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) := by
    convert pow_div_pow_eq N M hNpos hMpos (1 - j) using 1; norm_cast
  linear_combination
    (2 * Real.pi * Complex.I * perronEndpointWeight ((M : ℝ) / (N : ℝ)) : ℂ) * hprod

lemma natCast_cpow_one_sub_eq (M : ℕ) (hM : M ≠ 0) (j : ℝ) :
    (M : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) =
      (M : ℂ) * Complex.exp (-(Complex.log (M : ℂ)) * (j : ℂ)) := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  have hexp : (((1 - j : ℝ) : ℝ) : ℂ) = (1 : ℂ) + (-(j : ℂ)) := by
    push_cast
    ring
  rw [hexp, Complex.cpow_add _ _ hM0, Complex.cpow_one, Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero hM0, ← Complex.exp_neg]
  ring

lemma continuous_natCast_cpow_one_sub (M : ℕ) (hM : M ≠ 0) :
    Continuous (fun j : ℝ => (M : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ)) := by
  have hcont : Continuous (fun j : ℝ => (((1 - j : ℝ) : ℝ) : ℂ)) := by fun_prop
  exact hcont.const_cpow (Or.inl (by exact_mod_cast hM))

lemma integral_natCast_cpow_one_sub (M : ℕ) (hM : 2 ≤ M) (j J : ℝ) :
    (∫ θ : ℝ in j..J, (M : ℂ) ^ (((1 - θ : ℝ) : ℝ) : ℂ)) =
      ((M : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) -
        (M : ℂ) ^ (((1 - J : ℝ) : ℝ) : ℂ)) / (Real.log (M : ℝ) : ℂ) := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hlog : Complex.log (M : ℂ) = (Real.log (M : ℝ) : ℂ) := by
    have h := (Complex.ofReal_log
      (by exact_mod_cast (show 0 ≤ M by omega) : (0 : ℝ) ≤ (M : ℝ))).symm
    norm_cast at h
  have hlogne : (Real.log (M : ℝ) : ℂ) ≠ 0 := by
    have hM1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
    exact_mod_cast (ne_of_gt (Real.log_pos hM1))
  simp_rw [natCast_cpow_one_sub_eq M (by omega), hlog,
    intervalIntegral.integral_const_mul]
  rw [integral_exp_mul_complex (c := -(Real.log (M : ℝ) : ℂ)) (by simpa using hlogne)]
  field_simp
  ring

lemma logMellinDerivativePerronVertReal_eq_perronVert (N M : ℕ) (hN : 1 ≤ N)
    (hM : 1 ≤ M) (j : ℝ) {c : ℝ} (hc : 0 < c) (T : ℝ) :
    logMellinDerivativePerronVertReal N M j c T =
      (M : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) *
        (perronVert (M : ℝ) c T - perronVert ((M : ℝ) / (N : ℝ)) c T) := by
  have hNpos : 0 < N := by omega
  have hMpos : 0 < M := by omega
  rw [logMellinDerivativePerronVertReal_eq N M hN hM j hc.ne',
    perronVertAt_eq_mul_perronVert (M : ℝ) (1 - j) c T
      (by exact_mod_cast hMpos),
    perronVertAt_eq_mul_perronVert ((M : ℝ) / (N : ℝ)) (1 - j) c T
      (by positivity)]
  have hprod : (N : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) *
      ((↑((M : ℝ) / (N : ℝ)) : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ)) =
      (↑(M : ℝ) : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) := by
    convert pow_div_pow_eq N M hNpos hMpos (1 - j) using 1; norm_cast
  calc
    _ = (↑(M : ℝ) : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) * perronVert (M : ℝ) c T -
        ((N : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) *
          (↑((M : ℝ) / (N : ℝ)) : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ)) *
            perronVert ((M : ℝ) / (N : ℝ)) c T := by ring
    _ = (↑(M : ℝ) : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) *
        (perronVert (M : ℝ) c T - perronVert ((M : ℝ) / (N : ℝ)) c T) := by
      rw [mul_sub, ← hprod]

noncomputable def logMellinParameterTruncatedVert (N M : ℕ) (j J c T : ℝ) : ℂ :=
  ∫ θ : ℝ in j..J, logMellinDerivativePerronVertReal N M θ c T

lemma logMellinParameterTruncatedVert_eq (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (j J : ℝ) {c : ℝ} (hc : 0 < c) (T : ℝ) :
    logMellinParameterTruncatedVert N M j J c T =
      (∫ θ : ℝ in j..J, (M : ℂ) ^ (((1 - θ : ℝ) : ℝ) : ℂ)) *
        (perronVert (M : ℝ) c T - perronVert ((M : ℝ) / (N : ℝ)) c T) := by
  unfold logMellinParameterTruncatedVert
  simp_rw [logMellinDerivativePerronVertReal_eq_perronVert N M hN hM _ hc T]
  simpa only [mul_comm] using intervalIntegral.integral_const_mul
    (perronVert (M : ℝ) c T - perronVert ((M : ℝ) / (N : ℝ)) c T)
    (fun θ : ℝ => (M : ℂ) ^ (((1 - θ : ℝ) : ℝ) : ℂ))

lemma tendsto_logMellinParameterTruncatedVert_div (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (j J : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => logMellinParameterTruncatedVert N M j J c T /
      (2 * Real.pi * Complex.I : ℂ)) atTop
      (𝓝 ((if M < N then 1 else if N < M then 0 else 1 / 2) *
        (((M : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) -
          (M : ℂ) ^ (((1 - J : ℝ) : ℝ) : ℂ)) / (Real.log (M : ℝ) : ℂ)))) := by
  have hNpos : 0 < N := by omega
  have hMpos : 0 < M := by omega
  have hMN : 0 < (M : ℝ) / (N : ℝ) := by positivity
  have hlim := (perronVert_tendsto_endpoint (M : ℝ) (by exact_mod_cast hMpos) hc).sub
    (perronVert_tendsto_endpoint ((M : ℝ) / (N : ℝ)) hMN hc)
  have hlim' := hlim.const_mul
    (∫ θ : ℝ in j..J, (M : ℂ) ^ (((1 - θ : ℝ) : ℝ) : ℂ))
  simp_rw [logMellinParameterTruncatedVert_eq N M (by omega) (by omega) j J hc]
  convert hlim'.div_const (2 * Real.pi * Complex.I : ℂ) using 1
  symm
  congr 1
  rw [integral_natCast_cpow_one_sub M hM j J]
  rw [show 2 * Real.pi * Complex.I * perronEndpointWeight (M : ℝ) -
      2 * Real.pi * Complex.I * perronEndpointWeight ((M : ℝ) / (N : ℝ)) =
      (2 * Real.pi * Complex.I : ℂ) *
        (perronEndpointWeight (M : ℝ) - perronEndpointWeight ((M : ℝ) / (N : ℝ))) by ring,
    perronEndpointWeight_sub_eq N M hN hM]
  have hq : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  split_ifs <;> field_simp [hq]

lemma tendsto_natCast_cpow_one_sub_atTop (M : ℕ) (hM : 2 ≤ M) (_j : ℝ) :
    Tendsto (fun J : ℝ => (M : ℂ) ^ (((1 - J : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) := by
  have hM0 : M ≠ 0 := by omega
  have hlog : 0 < Real.log (M : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < M by omega)
  simp_rw [natCast_cpow_one_sub_eq M hM0]
  have harg : Tendsto (fun J : ℝ => -Real.log (M : ℝ) * J) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (f := fun J : ℝ => J) (l := atTop)
      (r := -Real.log (M : ℝ)) (by linarith)).2 tendsto_id
  have hexp : Tendsto (fun J : ℝ => Real.exp (-Real.log (M : ℝ) * J)) atTop (𝓝 0) := by
    convert Real.tendsto_exp_atBot.comp harg using 1; rfl
  have hexpC : Tendsto (fun J : ℝ => (Real.exp (-Real.log (M : ℝ) * J) : ℂ))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hexp
  have hres : Tendsto (fun J : ℝ => (M : ℂ) * Real.exp (-Real.log (M : ℝ) * J))
      atTop (𝓝 ((M : ℂ) * 0)) := Filter.Tendsto.const_mul (M : ℂ) hexpC
  simpa using hres

lemma tendsto_integral_natCast_cpow_one_sub (M : ℕ) (hM : 2 ≤ M) (j : ℝ) :
    Tendsto (fun J : ℝ => ∫ θ : ℝ in j..J, (M : ℂ) ^ (((1 - θ : ℝ) : ℝ) : ℂ))
      atTop (𝓝 ((M : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) / (Real.log (M : ℝ) : ℂ))) := by
  simp_rw [integral_natCast_cpow_one_sub M hM j]
  convert (tendsto_const_nhds.sub (tendsto_natCast_cpow_one_sub_atTop M hM j)).div_const
    (Real.log (M : ℝ) : ℂ) using 1; simp

lemma tendsto_logMellinParameterTruncatedVert_div_J (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (j : ℝ) {c : ℝ} (hc : 0 < c) (T : ℝ) :
    Tendsto (fun J : ℝ => logMellinParameterTruncatedVert N M j J c T /
      (2 * Real.pi * Complex.I : ℂ)) atTop
      (𝓝 (((M : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) / (Real.log (M : ℝ) : ℂ)) *
        (perronVert (M : ℝ) c T - perronVert ((M : ℝ) / (N : ℝ)) c T) /
        (2 * Real.pi * Complex.I : ℂ))) := by
  simp_rw [logMellinParameterTruncatedVert_eq N M (by omega) (by omega) j _ hc T]
  convert ((tendsto_integral_natCast_cpow_one_sub M hM j).mul
    (tendsto_const_nhds.sub tendsto_const_nhds)).div_const
      (2 * Real.pi * Complex.I : ℂ) using 1

noncomputable def logMellinParameterFinitePartCoeff (N M : ℕ) (j : ℝ) : ℂ :=
  if M < N then (M : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) / (Real.log (M : ℝ) : ℂ)
  else if N < M then 0
  else (1 / 2 : ℂ) * ((M : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) / (Real.log (M : ℝ) : ℂ))

lemma tendsto_logMellinParameterFinitePartCoeff (N M : ℕ) (_hN : 2 ≤ N) (hM : 2 ≤ M)
    (j : ℝ) :
    Tendsto (fun J : ℝ =>
      (if M < N then 1 else if N < M then 0 else 1 / 2) *
        (((M : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) -
          (M : ℂ) ^ (((1 - J : ℝ) : ℝ) : ℂ)) / (Real.log (M : ℝ) : ℂ)))
      atTop (𝓝 (logMellinParameterFinitePartCoeff N M j)) := by
  have hlim : Tendsto (fun J : ℝ =>
      ((M : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) -
        (M : ℂ) ^ (((1 - J : ℝ) : ℝ) : ℂ)) / (Real.log (M : ℝ) : ℂ))
      atTop (𝓝 ((M : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ) / (Real.log (M : ℝ) : ℂ))) := by
    convert ((tendsto_const_nhds : Tendsto (fun _ : ℝ =>
      (M : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ)) atTop
        (𝓝 ((M : ℂ) ^ (((1 - j : ℝ) : ℝ) : ℂ)))).sub
      (tendsto_natCast_cpow_one_sub_atTop M hM j)).div_const
        (Real.log (M : ℝ) : ℂ) using 1; simp
  unfold logMellinParameterFinitePartCoeff
  split_ifs with hMN hNM
  · simpa using hlim
  · simp
  · convert hlim.const_mul (1 / 2 : ℂ) using 1

end
