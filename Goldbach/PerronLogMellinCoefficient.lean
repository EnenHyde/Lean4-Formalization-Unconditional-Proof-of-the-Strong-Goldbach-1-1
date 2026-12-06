import Goldbach.PerronLogMellinDictionary
import Goldbach.PerronContour

open Complex MeasureTheory intervalIntegral Filter Set
open scoped BigOperators Topology

noncomputable section

/-- Vertical Perron integral for a pole at `a`, with the line written as `a + c + it`. -/
def perronVertAt (y a c T : ℝ) : ℂ :=
  I * ∫ t : ℝ in (-T)..T, perronNum y (a + c + t * I) / (c + t * I)

lemma perronVertAt_eq_mul_perronVert (y a c T : ℝ) (hy : 0 < y) :
    perronVertAt y a c T = (y : ℂ) ^ (a : ℂ) * perronVert y c T := by
  have hnum : ∀ t : ℝ,
      perronNum y (a + c + t * I) =
        perronNum y a * perronNum y (c + t * I) := by
    intro t
    unfold perronNum
    rw [← Complex.exp_add]
    congr 1
    ring
  have hpow : perronNum y a = (y : ℂ) ^ (a : ℂ) := perronNum_eq_cpow y hy a
  have hint : (∫ t : ℝ in (-T)..T,
      perronNum y (a + c + t * I) / (c + t * I)) =
      (y : ℂ) ^ (a : ℂ) * ∫ t : ℝ in (-T)..T,
        perronNum y (c + t * I) / (c + t * I) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [hnum, hpow]
    simp only [div_eq_mul_inv]
    ring
  unfold perronVertAt perronVert perronKernel
  rw [hint, smul_eq_mul]
  ring

lemma tendsto_perronVertAt (y a c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    Tendsto (fun T : ℝ => perronVertAt y a c T) atTop
      (𝓝 ((2 * Real.pi * Complex.I : ℂ) * ((y : ℂ) ^ (a : ℂ) * perronEndpointWeight y))) := by
  simp_rw [perronVertAt_eq_mul_perronVert y a c _ hy]
  convert tendsto_const_nhds.mul (perronVert_tendsto_endpoint y hy hc) using 1; ring

/-- The truncated inverse Mellin coefficient integral for `d/dj F_j`, with the line
`Re(s) = 1 - j + c`, `c > 0`. -/
def logMellinDerivativePerronVert (N M j : ℕ) (c T : ℝ) : ℂ :=
  I * ∫ t : ℝ in (-T)..T,
    perronNum (M : ℝ) (((1 : ℝ) - (j : ℝ) + c) + t * I) *
      logMellinDerivative N j (((1 : ℝ) - (j : ℝ) + c) + t * I)

lemma logMellinDerivativePerronVert_eq (N M j : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    logMellinDerivativePerronVert N M j c T =
      perronVertAt (M : ℝ) (1 - (j : ℝ)) c T -
        (N : ℂ) ^ (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ) *
          perronVertAt ((M : ℝ) / (N : ℝ)) (1 - (j : ℝ)) c T := by
  have hNpos : 0 < N := by omega
  have hMpos : 0 < M := by omega
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hden : ∀ t : ℝ,
      (((1 : ℝ) - (j : ℝ) + c) + t * I : ℂ) + (j : ℂ) - 1 ≠ 0 := by
    intro t heq
    have hre := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.one_re,
      Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_re] at hre
    norm_num at hre
    ring_nf at hre
    exact hc hre
  have hpow : ∀ t : ℝ,
      (N : ℂ) ^ ((1 : ℂ) -
        ((((1 : ℝ) - (j : ℝ) + c) + t * I : ℂ)) - (j : ℂ)) =
          (N : ℂ) ^ (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ) *
            perronNum (1 / (N : ℝ))
              ((((1 : ℝ) - (j : ℝ) + c) + t * I : ℂ)) := by
    intro t
    have hexp : (1 : ℂ) -
        ((((1 : ℝ) - (j : ℝ) + c) + t * I : ℂ)) - (j : ℂ) =
          (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ) -
            ((((1 : ℝ) - (j : ℝ) + c) + t * I : ℂ)) := by
      push_cast
      ring
    rw [hexp, Complex.cpow_sub _ _ hN0]
    have hneg : ((N : ℂ) ^ (((((1 : ℝ) - (j : ℝ) + c) + t * I : ℂ))))⁻¹ =
        perronNum (1 / (N : ℝ)) ((((1 : ℝ) - (j : ℝ) + c) + t * I : ℂ)) := by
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
      perronNum (M : ℝ) ((((1 : ℝ) - (j : ℝ) + c) + t * I : ℂ)) *
          perronNum (1 / (N : ℝ)) ((((1 : ℝ) - (j : ℝ) + c) + t * I : ℂ)) =
        perronNum ((M : ℝ) / (N : ℝ))
          ((((1 : ℝ) - (j : ℝ) + c) + t * I : ℂ)) := by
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
  unfold logMellinDerivativePerronVert perronVertAt
  calc
    I * (∫ t : ℝ in (-T)..T,
        perronNum (M : ℝ) (((1 : ℝ) - (j : ℝ) + c) + t * I) *
          logMellinDerivative N j (((1 : ℝ) - (j : ℝ) + c) + t * I)) =
        I * (∫ t : ℝ in (-T)..T,
          (perronNum (M : ℝ) (((1 : ℝ) - (j : ℝ) + c) + t * I) /
            ((c : ℂ) + t * I) -
            (N : ℂ) ^ (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ) *
              (perronNum ((M : ℝ) / (N : ℝ))
                (((1 : ℝ) - (j : ℝ) + c) + t * I) / ((c : ℂ) + t * I)))) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [logMellinDerivative_eq_div N j hN (hden t), hpow t]
      have hs : (((1 : ℝ) - (j : ℝ) + c) + t * I : ℂ) +
          (j : ℂ) - 1 = (c : ℂ) + t * I := by
        push_cast
        ring
      rw [hs]
      rw [← hprod t]
      ring
    _ = I * ((∫ t : ℝ in (-T)..T,
          perronNum (M : ℝ) (((1 : ℝ) - (j : ℝ) + c) + t * I) /
            ((c : ℂ) + t * I)) -
        ∫ t : ℝ in (-T)..T,
          (N : ℂ) ^ (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ) *
            (perronNum ((M : ℝ) / (N : ℝ))
              (((1 : ℝ) - (j : ℝ) + c) + t * I) / ((c : ℂ) + t * I))) := by
      rw [intervalIntegral.integral_sub]
      · have hden0 : ∀ t : ℝ, (c : ℂ) + t * I ≠ 0 := by
          intro t heq
          have hre := congrArg Complex.re heq
          exact hc (by simpa using hre)
        have hcont : Continuous (fun t : ℝ =>
            perronNum (M : ℝ) (((1 : ℝ) - (j : ℝ) + c) + t * I) /
              ((c : ℂ) + t * I)) := by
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
            (N : ℂ) ^ (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ) *
              (perronNum ((M : ℝ) / (N : ℝ))
                (((1 : ℝ) - (j : ℝ) + c) + t * I) / ((c : ℂ) + t * I))) := by
          unfold perronNum
          apply Continuous.mul continuous_const
          apply Continuous.div₀
          · exact Complex.continuous_exp.comp (by fun_prop)
          · fun_prop
          · exact hden0
        exact hcont.intervalIntegrable _ _
    _ = (I * ∫ t : ℝ in (-T)..T,
          perronNum (M : ℝ) (((1 : ℝ) - (j : ℝ) + c) + t * I) /
            ((c : ℂ) + t * I)) -
        (N : ℂ) ^ (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ) *
          (I * ∫ t : ℝ in (-T)..T,
            perronNum ((M : ℝ) / (N : ℝ))
              (((1 : ℝ) - (j : ℝ) + c) + t * I) / ((c : ℂ) + t * I)) := by
      rw [intervalIntegral.integral_const_mul]
      norm_cast
      ring
    _ = (I * ∫ t : ℝ in (-T)..T,
          perronNum (M : ℝ) (((1 : ℝ) - (j : ℝ) + c) + t * I) /
            ((c : ℂ) + t * I)) -
        (N : ℂ) ^ (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ) *
          (I * ∫ t : ℝ in (-T)..T,
            perronNum ((M : ℝ) / (N : ℝ))
              (((1 : ℝ) - (j : ℝ) + c) + t * I) / ((c : ℂ) + t * I)) := by
      norm_cast
  norm_cast

lemma pow_div_pow_eq (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (a : ℝ) :
    (↑(N : ℝ) : ℂ) ^ (a : ℂ) * (↑((M : ℝ) / (N : ℝ)) : ℂ) ^ (a : ℂ) =
      (↑(M : ℝ) : ℂ) ^ (a : ℂ) := by
  rw [← Complex.ofReal_cpow (by exact_mod_cast hN.le : (0 : ℝ) ≤ (N : ℝ)),
    ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (M : ℝ) / (N : ℝ)),
    ← Complex.ofReal_cpow (by exact_mod_cast hM.le : (0 : ℝ) ≤ (M : ℝ)),
    ← Complex.ofReal_mul, ← Real.mul_rpow (by exact_mod_cast hN.le)
      (by positivity : (0 : ℝ) ≤ (M : ℝ) / (N : ℝ))]
  congr 1
  field_simp

lemma tendsto_logMellinDerivativePerronVert (N M j : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => logMellinDerivativePerronVert N M j c T) atTop
      (𝓝 ((2 * Real.pi * Complex.I : ℂ) *
        ((M : ℂ) ^ (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ) *
          (perronEndpointWeight (M : ℝ) - perronEndpointWeight ((M : ℝ) / (N : ℝ)))))) := by
  have hNpos : 0 < N := by omega
  have hMpos : 0 < M := by omega
  have hMN : 0 < (M : ℝ) / (N : ℝ) := by positivity
  simp_rw [logMellinDerivativePerronVert_eq N M j hN hM hc.ne']
  have hfirst := tendsto_perronVertAt (M : ℝ) (1 - (j : ℝ)) c
    (by exact_mod_cast hMpos) hc
  have hsecond := tendsto_perronVertAt ((M : ℝ) / (N : ℝ)) (1 - (j : ℝ)) c hMN hc
  have hsecond' := hsecond.const_mul
    ((N : ℂ) ^ (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ))
  simp only [Complex.ofReal_natCast] at hfirst
  convert hfirst.sub hsecond' using 1
  congr 1
  have hprod : (N : ℂ) ^ (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ) *
      ((↑((M : ℝ) / (N : ℝ)) : ℂ) ^ (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ)) =
      (M : ℂ) ^ (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ) := by
    convert pow_div_pow_eq N M hNpos hMpos (1 - (j : ℝ)) using 1 <;> norm_cast
  linear_combination
    (2 * Real.pi * Complex.I * perronEndpointWeight ((M : ℝ) / (N : ℝ)) : ℂ) * hprod

lemma perronEndpointWeight_sub_eq (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M) :
    perronEndpointWeight (M : ℝ) - perronEndpointWeight ((M : ℝ) / (N : ℝ)) =
      if M < N then 1 else if N < M then 0 else 1 / 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  rcases lt_trichotomy M N with h | h | h
  · have hr : (M : ℝ) / (N : ℝ) < 1 :=
      (div_lt_one hNpos).2 (by exact_mod_cast h)
    simp [perronEndpointWeight, hM1, hr.le, ne_of_lt hr, h]
  · subst M
    norm_num [perronEndpointWeight, hM1, ne_of_gt hNpos]
  · have hr : 1 < (M : ℝ) / (N : ℝ) :=
      (one_lt_div hNpos).2 (by exact_mod_cast h)
    simp [perronEndpointWeight, hM1, hr, h, not_lt.mpr h.le]

lemma tendsto_logMellinDerivativePerronVert_div (N M j : ℕ)
    (hN : 2 ≤ N) (hM : 2 ≤ M) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ =>
      logMellinDerivativePerronVert N M j c T / (2 * Real.pi * Complex.I : ℂ))
      atTop (𝓝 ((M : ℂ) ^ (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ) *
        (if M < N then 1 else if N < M then 0 else 1 / 2))) := by
  have hq : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  convert (tendsto_logMellinDerivativePerronVert N M j (by omega) (by omega) hc).div_const
    (2 * Real.pi * Complex.I : ℂ) using 1
  simp only [perronEndpointWeight_sub_eq N M hN hM]
  split_ifs <;> simp [hq]

end
