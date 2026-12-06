import Goldbach.PerronProductDecomposition
import Goldbach.PerronLogMellinRegularized
import Goldbach.PerronLogMellinLeftBound

open Complex MeasureTheory
open scoped BigOperators

noncomputable section

def E1momentCoeff (N j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)

def L3momentCoeff (N j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j / (Nat.factorial j : ℂ) * (L3moment N j : ℂ)

lemma E1momentPartial_eq_sum_coeff (N J : ℕ) (t : ℝ) :
    E1momentPartial N J t =
      ∑ j ∈ Finset.range (J + 1), E1momentCoeff N j * (t : ℂ) ^ j := by
  unfold E1momentPartial E1momentCoeff
  apply Finset.sum_congr rfl
  intro j hj
  rw [neg_pow (t : ℂ) j]
  ring

lemma L3momentPartial_eq_sum_coeff (N J : ℕ) (t : ℝ) :
    L3momentPartial N J t =
      ∑ j ∈ Finset.range (J + 1), L3momentCoeff N j * (t : ℂ) ^ j := by
  unfold L3momentPartial L3momentCoeff
  apply Finset.sum_congr rfl
  intro j hj
  rw [neg_pow (t : ℂ) j]
  ring

def secondClassSingularMellinIntegrand (N J : ℕ) (_s : ℂ) (t : ℝ) : ℂ :=
  (∑ j ∈ Finset.range (J + 1), L3momentCoeff N j) /
    ((t : ℂ) * Complex.log (1 / (t : ℂ)))

def secondClassFinitePartMellinIntegrand (N J : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  (∑ j ∈ Finset.range (J + 1), E1momentCoeff N j * mellinWeight s t *
    (-(M1U (paramP N : ℝ) : ℂ) * ((t : ℂ) ^ j / (t : ℂ)) *
        Complex.log (1 / (t : ℂ)) +
      (constC0 : ℂ) * ((t : ℂ) ^ j / (t : ℂ)))) +
  (∑ j ∈ Finset.range (J + 1), L3momentCoeff N j *
    (regularizedLogKernel (s + (j : ℂ) - 1) t -
      mellinWeight s t * ((t : ℂ) ^ j / (t : ℂ)) / (logN N : ℂ) +
      (constC3 : ℂ) * mellinWeight s t * (t : ℂ) ^ j))

lemma complex_log_one_div_of_pos {t : ℝ} (ht : 0 < t) :
    Complex.log (1 / (t : ℂ)) = (Real.log (1 / t) : ℂ) := by
  rw [show (1 / (t : ℂ)) = ((1 / t : ℝ) : ℂ) by push_cast; ring]
  exact (Complex.ofReal_log (one_div_pos.mpr ht).le).symm

lemma cpow_mellinWeight_mul_nat (s : ℂ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (s - 1) * (t : ℂ) ^ j =
      (t : ℂ) ^ (s + (j : ℂ) - 2) * (t : ℂ) := by
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  calc
    (t : ℂ) ^ (s - 1) * (t : ℂ) ^ j = (t : ℂ) ^ (s - 1 + (j : ℂ)) := by
      rw [Complex.cpow_add _ _ htC]
      simp only [Complex.cpow_natCast]
    _ = (t : ℂ) ^ (s + (j : ℂ) - 2) * (t : ℂ) := by
      rw [show s - 1 + (j : ℂ) = (s + (j : ℂ) - 2) + 1 by ring,
        Complex.cpow_add _ _ htC]
      simp

lemma mellinWeight_mul_secondClass_eq_finitePart_add_singular
    (N J : ℕ) (s : ℂ) {t : ℝ} (htpos : 0 < t) (ht : t ≠ 1) :
    mellinWeight s t * EprodSecondClass N J t =
      secondClassFinitePartMellinIntegrand N J s t +
        secondClassSingularMellinIntegrand N J s t := by
  unfold EprodSecondClass
  rw [E1momentPartial_eq_sum_coeff, L3momentPartial_eq_sum_coeff]
  unfold E1mean L3mean secondClassFinitePartMellinIntegrand mellinWeight
  unfold secondClassSingularMellinIntegrand
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [regularizedLogKernel_of_ne _ htpos ht]
  simp_rw [complex_log_one_div_of_pos htpos]
  ring_nf
  have hpow := cpow_mellinWeight_mul_nat s j htpos
  rw [show s - 1 = -1 + s by ring] at hpow
  rw [hpow]
  unfold E1momentCoeff L3momentCoeff
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
  have hexp : (t : ℂ) ^ (-2 + s + (j : ℂ)) = (t : ℂ) ^ (s + (j : ℂ) - 2) := by
    congr 1
    ring
  have htinv : (t : ℂ) * (t : ℂ)⁻¹ = 1 := mul_inv_cancel₀ htC
  field_simp [htC]
  rw [hexp, Complex.cpow_neg_one]
  linear_combination
    ((L3moment N j : ℂ) * ((Real.log (1 / t) : ℂ))⁻¹ *
      ((Nat.factorial j : ℂ))⁻¹) * htinv

lemma mellinWeight_mul_secondClass_eq_finitePart_add_singular_ae
    (N J : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    (fun t => mellinWeight s t * EprodSecondClass N J t)
      =ᵐ[volume.restrict (Set.Ioo (1 / (N : ℝ)) 1)]
      (fun t => secondClassFinitePartMellinIntegrand N J s t +
        secondClassSingularMellinIntegrand N J s t) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  exact mellinWeight_mul_secondClass_eq_finitePart_add_singular N J s
    (lt_of_lt_of_le (one_div_pos.mpr hNpos) ht.1.le) (ne_of_lt ht.2)

def mellinPowerLogIntegral (N j : ℕ) (s : ℂ) : ℂ :=
  ∫ t in (1 / (N : ℝ))..(1 : ℝ),
    (t : ℂ) ^ (s + (j : ℂ) - 2) * (Real.log (1 / t) : ℂ)

def mellinPowerIntegral (N j : ℕ) (s : ℂ) : ℂ :=
  ∫ t in (1 / (N : ℝ))..(1 : ℝ), (t : ℂ) ^ (s + (j : ℂ) - 2)

def mellinPowerNextIntegral (N j : ℕ) (s : ℂ) : ℂ :=
  ∫ t in (1 / (N : ℝ))..(1 : ℝ), (t : ℂ) ^ (s + (j : ℂ) - 1)

lemma mellinPowerIntegral_eq (N j : ℕ) {s : ℂ}
    (hs : 0 < (s + (j : ℂ) - 1).re) :
    mellinPowerIntegral N j s =
      (1 - (N : ℂ) ^ (((1 : ℝ) - (j : ℝ) : ℝ) - s)) /
        (s + (j : ℂ) - 1) := by
  have hs' : (1 : ℝ) - (j : ℝ) < s.re := by
    have h : 0 < s.re + (j : ℝ) - 1 := by simpa using hs
    linarith
  have h := mellin_dictionary_power_interval N (1 - (j : ℝ)) s hs'
  have heq : (fun t : ℝ => (t : ℂ) ^ (s + (j : ℂ) - 2)) =
      (fun t : ℝ => (t : ℂ) ^ (s - 1 - (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ))) := by
    funext t
    congr 1
    push_cast
    ring
  have hden : s + (j : ℂ) - 1 = s - (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  have hnum : (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ) - s =
      (((1 : ℝ) - (j : ℝ) : ℝ) - s) := by simp
  unfold mellinPowerIntegral
  rw [heq]
  simpa only [one_div, hden, hnum] using h

lemma mellinPowerNextIntegral_eq (N j : ℕ) {s : ℂ}
    (hs : 0 < (s + (j : ℂ) - 1).re) :
    mellinPowerNextIntegral N j s =
      (1 - (N : ℂ) ^ ((-(j : ℝ) : ℝ) - s)) /
        (s + (j : ℂ)) := by
  have hs' : -(j : ℝ) < s.re := by
    have h : 0 < s.re + (j : ℝ) - 1 := by simpa using hs
    linarith
  have h := mellin_dictionary_power_interval N (-(j : ℝ)) s hs'
  have heq : (fun t : ℝ => (t : ℂ) ^ (s + (j : ℂ) - 1)) =
      (fun t : ℝ => (t : ℂ) ^ (s - 1 - (((-(j : ℝ) : ℝ) : ℂ)))) := by
    funext t
    congr 1
    push_cast
    ring
  have hden : s + (j : ℂ) = s - (((-(j : ℝ) : ℝ) : ℂ)) := by
    push_cast
    ring
  have hnum : (((-(j : ℝ) : ℝ) : ℂ)) - s = ((-(j : ℝ) : ℝ) - s) := by
    simp
  unfold mellinPowerNextIntegral
  rw [heq]
  simpa only [one_div, hden, hnum] using h

def secondClassFinitePartMellin (N J : ℕ) (s : ℂ) : ℂ :=
  (∑ j ∈ Finset.range (J + 1), E1momentCoeff N j *
    (-(M1U (paramP N : ℝ) : ℂ) * mellinPowerLogIntegral N j s +
      (constC0 : ℂ) * mellinPowerIntegral N j s)) +
  (∑ j ∈ Finset.range (J + 1), L3momentCoeff N j *
    (-logMellinF N j s - mellinPowerIntegral N j s / (logN N : ℂ) +
      (constC3 : ℂ) * mellinPowerNextIntegral N j s))

lemma cpow_mellinWeight_mul_nat_div (s : ℂ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (s - 1) * (t : ℂ) ^ j / (t : ℂ) =
      (t : ℂ) ^ (s + (j : ℂ) - 2) := by
  have h := cpow_mellinWeight_mul_nat s j ht
  calc
    (t : ℂ) ^ (s - 1) * (t : ℂ) ^ j / (t : ℂ) =
        ((t : ℂ) ^ (s + (j : ℂ) - 2) * (t : ℂ)) / (t : ℂ) := by rw [h]
    _ = (t : ℂ) ^ (s + (j : ℂ) - 2) := by
      field_simp [show (t : ℂ) ≠ 0 by exact_mod_cast ht.ne']

lemma cpow_mellinWeight_mul_nat_next (s : ℂ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (s - 1) * (t : ℂ) ^ j = (t : ℂ) ^ (s + (j : ℂ) - 1) := by
  rw [cpow_mellinWeight_mul_nat s j ht]
  rw [show s + (j : ℂ) - 2 = (s + (j : ℂ) - 1) - 1 by ring,
    Complex.cpow_sub _ _ (show (t : ℂ) ≠ 0 by exact_mod_cast ht.ne'),
    Complex.cpow_one]
  field_simp [show (t : ℂ) ≠ 0 by exact_mod_cast ht.ne']

lemma cpow_mellinWeight_mul_nat_div_assoc (s : ℂ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (s - 1) * ((t : ℂ) ^ j / (t : ℂ)) =
      (t : ℂ) ^ (s + (j : ℂ) - 2) := by
  rw [← mul_div_assoc, cpow_mellinWeight_mul_nat_div s j ht]

lemma secondClassFinitePartMellinIntegrand_eq (N J : ℕ) (s : ℂ) {t : ℝ}
    (ht : 0 < t) :
    secondClassFinitePartMellinIntegrand N J s t =
      (∑ j ∈ Finset.range (J + 1), E1momentCoeff N j *
        (-(M1U (paramP N : ℝ) : ℂ) *
            ((t : ℂ) ^ (s + (j : ℂ) - 2) * (Real.log (1 / t) : ℂ)) +
          (constC0 : ℂ) * (t : ℂ) ^ (s + (j : ℂ) - 2))) +
      (∑ j ∈ Finset.range (J + 1), L3momentCoeff N j *
        (regularizedLogKernel (s + (j : ℂ) - 1) t -
          (t : ℂ) ^ (s + (j : ℂ) - 2) / (logN N : ℂ) +
          (constC3 : ℂ) * (t : ℂ) ^ (s + (j : ℂ) - 1))) := by
  unfold secondClassFinitePartMellinIntegrand mellinWeight
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro j hj
    calc
      E1momentCoeff N j * (t : ℂ) ^ (s - 1) *
          (-(M1U (paramP N : ℝ) : ℂ) * ((t : ℂ) ^ j / (t : ℂ)) *
              Complex.log (1 / (t : ℂ)) +
            (constC0 : ℂ) * ((t : ℂ) ^ j / (t : ℂ))) =
        E1momentCoeff N j *
          (-(M1U (paramP N : ℝ) : ℂ) *
              ((t : ℂ) ^ (s - 1) * ((t : ℂ) ^ j / (t : ℂ))) *
                Complex.log (1 / (t : ℂ)) +
            (constC0 : ℂ) * ((t : ℂ) ^ (s - 1) * ((t : ℂ) ^ j / (t : ℂ)))) := by ring
      _ = _ := by
        rw [cpow_mellinWeight_mul_nat_div_assoc s j ht, complex_log_one_div_of_pos ht]
        ring
  · apply Finset.sum_congr rfl
    intro j hj
    calc
      L3momentCoeff N j *
          (regularizedLogKernel (s + (j : ℂ) - 1) t -
            (t : ℂ) ^ (s - 1) * ((t : ℂ) ^ j / (t : ℂ)) / (logN N : ℂ) +
            (constC3 : ℂ) * (t : ℂ) ^ (s - 1) * (t : ℂ) ^ j) =
        L3momentCoeff N j *
          (regularizedLogKernel (s + (j : ℂ) - 1) t -
            ((t : ℂ) ^ (s - 1) * ((t : ℂ) ^ j / (t : ℂ))) / (logN N : ℂ) +
            (constC3 : ℂ) * ((t : ℂ) ^ (s - 1) * (t : ℂ) ^ j)) := by ring
      _ = _ := by
        rw [cpow_mellinWeight_mul_nat_div_assoc s j ht, cpow_mellinWeight_mul_nat_next s j ht]

lemma intervalIntegrable_regularizedLogKernel (N : ℕ) (hN : 1 ≤ N) (z : ℂ) :
    IntervalIntegrable (regularizedLogKernel z) volume (1 / (N : ℝ)) 1 := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : 1 / (N : ℝ) ≤ (1 : ℝ) := (div_le_one (by positivity)).2 hNr
  apply ContinuousOn.intervalIntegrable
  exact (continuousOn_regularizedLogKernel z).mono (by
    intro t ht
    rw [Set.uIcc_of_le ha] at ht
    exact lt_of_lt_of_le (one_div_pos.mpr (by linarith)) ht.1)

lemma intervalIntegrable_mellinPower (N j : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (s + (j : ℂ) - 2)) volume
      (1 / (N : ℝ)) 1 := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : 1 / (N : ℝ) ≤ (1 : ℝ) := (div_le_one (by positivity)).2 hNr
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le ha] at ht
  exact (Complex.continuousAt_ofReal_cpow_const t (s + (j : ℂ) - 2)
    (Or.inr (ne_of_gt (lt_of_lt_of_le (one_div_pos.mpr (by linarith)) ht.1)))).continuousWithinAt

lemma intervalIntegrable_mellinPowerLog (N j : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    IntervalIntegrable (fun t : ℝ =>
      (t : ℂ) ^ (s + (j : ℂ) - 2) * (Real.log (1 / t) : ℂ)) volume
      (1 / (N : ℝ)) 1 := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : 1 / (N : ℝ) ≤ (1 : ℝ) := (div_le_one (by positivity)).2 hNr
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have hpos : ∀ t ∈ Set.uIcc (1 / (N : ℝ)) 1, 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le ha] at ht
    exact lt_of_lt_of_le (one_div_pos.mpr (by linarith)) ht.1
  have hlog : ContinuousOn (fun t : ℝ => (Real.log (1 / t) : ℂ))
      (Set.uIcc (1 / (N : ℝ)) 1) := by
    apply Complex.continuous_ofReal.comp_continuousOn
    apply ContinuousOn.log
    · exact continuousOn_const.div continuousOn_id (fun t ht => (hpos t ht).ne')
    · intro t ht
      exact one_div_ne_zero (hpos t ht).ne'
  exact ((Complex.continuousAt_ofReal_cpow_const t (s + (j : ℂ) - 2)
    (Or.inr (ne_of_gt (hpos t ht)))).continuousWithinAt).mul (hlog t ht)

lemma intervalIntegrable_mellinPowerNext (N j : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (s + (j : ℂ) - 1)) volume
      (1 / (N : ℝ)) 1 := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : 1 / (N : ℝ) ≤ (1 : ℝ) := (div_le_one (by positivity)).2 hNr
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le ha] at ht
  exact (Complex.continuousAt_ofReal_cpow_const t (s + (j : ℂ) - 1)
    (Or.inr (ne_of_gt (lt_of_lt_of_le (one_div_pos.mpr (by linarith)) ht.1)))).continuousWithinAt

lemma intervalIntegrable_secondClassFinitePartTerm (N j : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    IntervalIntegrable (fun t : ℝ =>
      E1momentCoeff N j *
        (-(M1U (paramP N : ℝ) : ℂ) *
            ((t : ℂ) ^ (s + (j : ℂ) - 2) * (Real.log (1 / t) : ℂ)) +
          (constC0 : ℂ) * (t : ℂ) ^ (s + (j : ℂ) - 2)) +
      L3momentCoeff N j *
        (regularizedLogKernel (s + (j : ℂ) - 1) t -
          (t : ℂ) ^ (s + (j : ℂ) - 2) / (logN N : ℂ) +
          (constC3 : ℂ) * (t : ℂ) ^ (s + (j : ℂ) - 1))) volume
      (1 / (N : ℝ)) 1 := by
  have hE : IntervalIntegrable (fun t : ℝ =>
      E1momentCoeff N j *
        (-(M1U (paramP N : ℝ) : ℂ) *
            ((t : ℂ) ^ (s + (j : ℂ) - 2) * (Real.log (1 / t) : ℂ)) +
          (constC0 : ℂ) * (t : ℂ) ^ (s + (j : ℂ) - 2))) volume
      (1 / (N : ℝ)) 1 := by
    exact (((intervalIntegrable_mellinPowerLog N j hN s).const_mul
      (-(M1U (paramP N : ℝ) : ℂ))).add
      ((intervalIntegrable_mellinPower N j hN s).const_mul (constC0 : ℂ))).const_mul
        (E1momentCoeff N j)
  have hdiv : IntervalIntegrable (fun t : ℝ =>
      (t : ℂ) ^ (s + (j : ℂ) - 2) / (logN N : ℂ)) volume
      (1 / (N : ℝ)) 1 := by
    simpa only [div_eq_mul_inv] using
      (intervalIntegrable_mellinPower N j hN s).mul_const (logN N : ℂ)⁻¹
  have hL : IntervalIntegrable (fun t : ℝ =>
      L3momentCoeff N j *
        (regularizedLogKernel (s + (j : ℂ) - 1) t -
          (t : ℂ) ^ (s + (j : ℂ) - 2) / (logN N : ℂ) +
          (constC3 : ℂ) * (t : ℂ) ^ (s + (j : ℂ) - 1))) volume
      (1 / (N : ℝ)) 1 := by
    exact (((intervalIntegrable_regularizedLogKernel N hN _).sub hdiv).add
      ((intervalIntegrable_mellinPowerNext N j hN s).const_mul (constC3 : ℂ))).const_mul
        (L3momentCoeff N j)
  exact hE.add hL

lemma integral_secondClassFinitePartTerm (N j : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    (∫ t in (1 / (N : ℝ))..(1 : ℝ),
      E1momentCoeff N j *
        (-(M1U (paramP N : ℝ) : ℂ) *
            ((t : ℂ) ^ (s + (j : ℂ) - 2) * (Real.log (1 / t) : ℂ)) +
          (constC0 : ℂ) * (t : ℂ) ^ (s + (j : ℂ) - 2)) +
      L3momentCoeff N j *
        (regularizedLogKernel (s + (j : ℂ) - 1) t -
          (t : ℂ) ^ (s + (j : ℂ) - 2) / (logN N : ℂ) +
          (constC3 : ℂ) * (t : ℂ) ^ (s + (j : ℂ) - 1))) =
      E1momentCoeff N j *
        (-(M1U (paramP N : ℝ) : ℂ) * mellinPowerLogIntegral N j s +
          (constC0 : ℂ) * mellinPowerIntegral N j s) +
      L3momentCoeff N j *
        (-logMellinF N j s - mellinPowerIntegral N j s / (logN N : ℂ) +
          (constC3 : ℂ) * mellinPowerNextIntegral N j s) := by
  have hlog := intervalIntegrable_mellinPowerLog N j hN s
  have hpow := intervalIntegrable_mellinPower N j hN s
  have hnext := intervalIntegrable_mellinPowerNext N j hN s
  have hreg := intervalIntegrable_regularizedLogKernel N hN (s + (j : ℂ) - 1)
  have hdiv : IntervalIntegrable (fun t : ℝ =>
      (t : ℂ) ^ (s + (j : ℂ) - 2) / (logN N : ℂ)) volume
      (1 / (N : ℝ)) 1 := by
    simpa only [div_eq_mul_inv] using hpow.mul_const (logN N : ℂ)⁻¹
  have hE : IntervalIntegrable (fun t : ℝ =>
      E1momentCoeff N j *
        (-(M1U (paramP N : ℝ) : ℂ) *
            ((t : ℂ) ^ (s + (j : ℂ) - 2) * (Real.log (1 / t) : ℂ)) +
          (constC0 : ℂ) * (t : ℂ) ^ (s + (j : ℂ) - 2))) volume
      (1 / (N : ℝ)) 1 := by
    exact (((hlog.const_mul (-(M1U (paramP N : ℝ) : ℂ))).add
      (hpow.const_mul (constC0 : ℂ))).const_mul (E1momentCoeff N j))
  have hL : IntervalIntegrable (fun t : ℝ =>
      L3momentCoeff N j *
        (regularizedLogKernel (s + (j : ℂ) - 1) t -
          (t : ℂ) ^ (s + (j : ℂ) - 2) / (logN N : ℂ) +
          (constC3 : ℂ) * (t : ℂ) ^ (s + (j : ℂ) - 1))) volume
      (1 / (N : ℝ)) 1 := by
    exact (((hreg.sub hdiv).add (hnext.const_mul (constC3 : ℂ))).const_mul
      (L3momentCoeff N j))
  rw [intervalIntegral.integral_add hE hL]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  congr 1
  · rw [intervalIntegral.integral_add (hlog.const_mul (-(M1U (paramP N : ℝ) : ℂ)))
      (hpow.const_mul (constC0 : ℂ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    unfold mellinPowerLogIntegral mellinPowerIntegral
    ring
  · rw [intervalIntegral.integral_add (hreg.sub hdiv) (hnext.const_mul (constC3 : ℂ)),
      intervalIntegral.integral_sub hreg hdiv, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div,
      intervalIntegral_regularizedLogKernel_eq_logMellinF N j hN s]
    unfold mellinPowerIntegral mellinPowerNextIntegral
    ring

lemma integral_secondClassFinitePartMellinIntegrand (N J : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    (∫ t in (1 / (N : ℝ))..(1 : ℝ), secondClassFinitePartMellinIntegrand N J s t) =
      secondClassFinitePartMellin N J s := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : 1 / (N : ℝ) ≤ (1 : ℝ) := (div_le_one (by positivity)).2 hNr
  have heq : ∀ t ∈ Set.uIcc (1 / (N : ℝ)) 1,
      secondClassFinitePartMellinIntegrand N J s t =
        ∑ j ∈ Finset.range (J + 1),
          (E1momentCoeff N j *
            (-(M1U (paramP N : ℝ) : ℂ) *
                ((t : ℂ) ^ (s + (j : ℂ) - 2) * (Real.log (1 / t) : ℂ)) +
              (constC0 : ℂ) * (t : ℂ) ^ (s + (j : ℂ) - 2)) +
          L3momentCoeff N j *
            (regularizedLogKernel (s + (j : ℂ) - 1) t -
              (t : ℂ) ^ (s + (j : ℂ) - 2) / (logN N : ℂ) +
              (constC3 : ℂ) * (t : ℂ) ^ (s + (j : ℂ) - 1))) := by
    intro t ht
    rw [Set.uIcc_of_le ha] at ht
    rw [secondClassFinitePartMellinIntegrand_eq N J s
      (lt_of_lt_of_le (one_div_pos.mpr (by linarith)) ht.1)]
    exact (Finset.sum_add_distrib).symm
  rw [intervalIntegral.integral_congr heq,
    intervalIntegral.integral_finsetSum (fun j hj =>
      intervalIntegrable_secondClassFinitePartTerm N j hN s)]
  unfold secondClassFinitePartMellin
  simp_rw [integral_secondClassFinitePartTerm N _ hN s]
  exact Finset.sum_add_distrib

lemma mellinPowerIntegral_eq_of_ne (N j : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hz : s + (j : ℂ) - 1 ≠ 0) :
    mellinPowerIntegral N j s =
      (1 - (N : ℂ) ^ (1 - s - (j : ℂ))) / (s + (j : ℂ) - 1) := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one hNr
  have ha : 1 / (N : ℝ) ≤ (1 : ℝ) := (div_le_one hNpos).2 hNr
  have hpos : ∀ t ∈ Set.uIcc (1 / (N : ℝ)) 1, 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le ha] at ht
    exact lt_of_lt_of_le (one_div_pos.mpr hNpos) ht.1
  have hderiv : ∀ t ∈ Set.uIcc (1 / (N : ℝ)) 1,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (s + (j : ℂ) - 1) / (s + (j : ℂ) - 1))
        ((t : ℂ) ^ (s + (j : ℂ) - 2)) t := by
    intro t ht
    have ht' := hasDerivAt_ofReal_cpow_const (hpos t ht).ne' hz
    have hh := ht'.div_const (s + (j : ℂ) - 1)
    rw [show s + (j : ℂ) - 1 - 1 = s + (j : ℂ) - 2 by ring] at hh
    field_simp [hz] at hh
    exact hh
  have hip := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_mellinPower N j hN s)
  unfold mellinPowerIntegral
  rw [hip]
  have hpowN : ((1 / (N : ℝ) : ℝ) : ℂ) ^ (s + (j : ℂ) - 1) =
      (N : ℂ) ^ (1 - s - (j : ℂ)) := by
    rw [show ((1 / (N : ℝ) : ℝ) : ℂ) = (N : ℂ)⁻¹ by
      push_cast
      exact one_div (N : ℂ)]
    have harg : (N : ℂ).arg ≠ Real.pi := by
      rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_num,
        Complex.arg_ofReal_of_nonneg hNpos.le]
      exact Ne.symm Real.pi_ne_zero
    calc
      (N : ℂ)⁻¹ ^ (s + (j : ℂ) - 1) = ((N : ℂ) ^ (s + (j : ℂ) - 1))⁻¹ :=
        Complex.inv_cpow _ _ harg
      _ = (N : ℂ) ^ (-(s + (j : ℂ) - 1)) := (Complex.cpow_neg _ _).symm
      _ = (N : ℂ) ^ (1 - s - (j : ℂ)) := by congr 1; ring
  rw [hpowN]
  simp only [Complex.ofReal_one, one_cpow]
  ring

lemma mellinPowerNextIntegral_eq_of_ne (N j : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hz : s + (j : ℂ) ≠ 0) :
    mellinPowerNextIntegral N j s =
      (1 - (N : ℂ) ^ (-s - (j : ℂ))) / (s + (j : ℂ)) := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one hNr
  have ha : 1 / (N : ℝ) ≤ (1 : ℝ) := (div_le_one hNpos).2 hNr
  have hpos : ∀ t ∈ Set.uIcc (1 / (N : ℝ)) 1, 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le ha] at ht
    exact lt_of_lt_of_le (one_div_pos.mpr hNpos) ht.1
  have hderiv : ∀ t ∈ Set.uIcc (1 / (N : ℝ)) 1,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (s + (j : ℂ)) / (s + (j : ℂ)))
        ((t : ℂ) ^ (s + (j : ℂ) - 1)) t := by
    intro t ht
    have ht' := hasDerivAt_ofReal_cpow_const (hpos t ht).ne' hz
    have hh := ht'.div_const (s + (j : ℂ))
    field_simp [hz] at hh
    exact hh
  have hip := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_mellinPowerNext N j hN s)
  unfold mellinPowerNextIntegral
  rw [hip]
  have hpowN : ((1 / (N : ℝ) : ℝ) : ℂ) ^ (s + (j : ℂ)) =
      (N : ℂ) ^ (-s - (j : ℂ)) := by
    rw [show ((1 / (N : ℝ) : ℝ) : ℂ) = (N : ℂ)⁻¹ by
      push_cast
      exact one_div (N : ℂ)]
    have harg : (N : ℂ).arg ≠ Real.pi := by
      rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_num,
        Complex.arg_ofReal_of_nonneg hNpos.le]
      exact Ne.symm Real.pi_ne_zero
    calc
      (N : ℂ)⁻¹ ^ (s + (j : ℂ)) = ((N : ℂ) ^ (s + (j : ℂ)))⁻¹ :=
        Complex.inv_cpow _ _ harg
      _ = (N : ℂ) ^ (-(s + (j : ℂ))) := (Complex.cpow_neg _ _).symm
      _ = (N : ℂ) ^ (-s - (j : ℂ)) := by congr 1; ring
  rw [hpowN]
  simp only [Complex.ofReal_one, one_cpow]
  ring

lemma mellinPowerLogIntegral_eq_of_ne (N j : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hz : s + (j : ℂ) - 1 ≠ 0) :
    mellinPowerLogIntegral N j s =
      (1 - (N : ℂ) ^ (1 - s - (j : ℂ)) -
        (s + (j : ℂ) - 1) * (Real.log (N : ℝ) : ℂ) *
          (N : ℂ) ^ (1 - s - (j : ℂ))) /
        (s + (j : ℂ) - 1) ^ 2 := by
  let z := s + (j : ℂ) - 1
  change z ≠ 0 at hz
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one hNr
  have ha : 1 / (N : ℝ) ≤ (1 : ℝ) := (div_le_one hNpos).2 hNr
  have hpos : ∀ t ∈ Set.uIcc (1 / (N : ℝ)) 1, 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le ha] at ht
    exact lt_of_lt_of_le (one_div_pos.mpr hNpos) ht.1
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ z / z)
      (Set.uIcc (1 / (N : ℝ)) 1) := by
    intro t ht
    exact ((Complex.continuousAt_ofReal_cpow_const t z
      (Or.inr (hpos t ht).ne')).div_const z).continuousWithinAt
  have hlog : ContinuousOn (fun t : ℝ => (Real.log (1 / t) : ℂ))
      (Set.uIcc (1 / (N : ℝ)) 1) := by
    apply Complex.continuous_ofReal.comp_continuousOn
    apply ContinuousOn.log
    · exact continuousOn_const.div continuousOn_id (fun t ht => (hpos t ht).ne')
    · intro t ht
      exact one_div_ne_zero (hpos t ht).ne'
  have hu' : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (z - 1)) volume
      (1 / (N : ℝ)) 1 := by
    convert intervalIntegrable_mellinPower N j hN s using 1
    funext t
    congr 1
    dsimp [z]
    ring
  have hv' : IntervalIntegrable (fun t : ℝ => -(1 / (t : ℂ))) volume
      (1 / (N : ℝ)) 1 := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have hc : ContinuousAt (fun x : ℝ => (1 : ℂ) / (x : ℂ)) t := by
      exact continuousAt_const.div Complex.continuous_ofReal.continuousAt
        (by exact_mod_cast (hpos t ht).ne')
    exact hc.neg.continuousWithinAt
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ => (Real.log (1 / t) : ℂ))
    (u' := fun t : ℝ => -(1 / (t : ℂ)))
    (v := fun t : ℝ => (t : ℂ) ^ z / z)
    (v' := fun t : ℝ => (t : ℂ) ^ (z - 1))
    (a := 1 / (N : ℝ)) (b := 1)
    (by intro t ht
        have hh := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) (hpos t (by simpa using ht)).ne'
        have hh' : HasDerivAt (fun y : ℝ => Real.log (1 / y)) (-(1 / t)) t := by
          convert hh.log (one_div_ne_zero (hpos t (by simpa using ht)).ne') using 1
          · funext y
            rfl
          · dsimp
            field_simp [(hpos t (by simpa using ht)).ne']
            ring
        simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one] using
          hh'.ofReal_comp)
    (by intro t ht
        have ht' := hasDerivAt_ofReal_cpow_const (hpos t (by simpa using ht)).ne' hz
        convert ht'.div_const z using 1
        field_simp [hz])
    hv' hu'
  have hlog1 : Real.log (1 / (1 : ℝ)) = 0 := by norm_num
  have hlogN : Real.log (1 / (1 / (N : ℝ))) = Real.log (N : ℝ) := by
    rw [one_div_one_div]
  have hpowint : mellinPowerIntegral N j s = (1 - (N : ℂ) ^ (1 - s - (j : ℂ))) / z := by
    have h := mellinPowerIntegral_eq_of_ne N j hN hz
    have hden : s + (j : ℂ) - 1 = z := rfl
    have hnum : (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ) - s = 1 - s - (j : ℂ) := by
      push_cast
      ring
    simpa only [hden, hnum] using h
  have hpowN : ((1 / (N : ℝ) : ℝ) : ℂ) ^ z = (N : ℂ) ^ (1 - s - (j : ℂ)) := by
    rw [show ((1 / (N : ℝ) : ℝ) : ℂ) = (N : ℂ)⁻¹ by
      push_cast
      exact one_div (N : ℂ)]
    have harg : (N : ℂ).arg ≠ Real.pi := by
      rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_num,
        Complex.arg_ofReal_of_nonneg hNpos.le]
      exact Ne.symm Real.pi_ne_zero
    calc
      (N : ℂ)⁻¹ ^ z = ((N : ℂ) ^ z)⁻¹ := Complex.inv_cpow _ _ harg
      _ = (N : ℂ) ^ (-z) := (Complex.cpow_neg _ _).symm
      _ = (N : ℂ) ^ (1 - s - (j : ℂ)) := by
        congr 1
        dsimp [z]
        ring
  unfold mellinPowerLogIntegral
  rw [show (fun t : ℝ => (t : ℂ) ^ (s + (j : ℂ) - 2) * (Real.log (1 / t) : ℂ)) =
      (fun t : ℝ => (Real.log (1 / t) : ℂ) * (t : ℂ) ^ (z - 1)) by
    funext t
    rw [mul_comm]
    congr 2
    dsimp [z]
    ring]
  rw [hip]
  simp only [hlog1, hlogN, Complex.ofReal_zero]
  have hint : (∫ t in (1 / (N : ℝ))..(1 : ℝ),
      -(1 / (t : ℂ)) * ((t : ℂ) ^ z / z)) = -(mellinPowerIntegral N j s) / z := by
    calc
      _ = ∫ t in (1 / (N : ℝ))..(1 : ℝ), -((t : ℂ) ^ (z - 1)) / z := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' := ht
        rw [Set.uIcc_of_le ha] at ht'
        have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (hpos t (by simpa using ht)).ne'
        dsimp only
        calc
          -(1 / (t : ℂ)) * ((t : ℂ) ^ z / z) = -((t : ℂ) ^ z / (t : ℂ)) / z := by ring
          _ = -((t : ℂ) ^ (z - 1)) / z := by
            conv_rhs => rw [Complex.cpow_sub _ _ htC, Complex.cpow_one]
      _ = _ := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_neg]
        unfold mellinPowerIntegral
        rw [show (fun t : ℝ => (t : ℂ) ^ (z - 1)) =
            (fun t : ℝ => (t : ℂ) ^ (s + (j : ℂ) - 2)) by
          funext t
          congr 1
          dsimp [z]
          ring]
  rw [hint, hpowN, hpowint]
  change 0 * ((1 : ℂ) ^ z / z) -
      (Real.log (N : ℝ) : ℂ) * ((N : ℂ) ^ (1 - s - (j : ℂ)) / z) -
      -((1 - (N : ℂ) ^ (1 - s - (j : ℂ))) / z) / z =
    (1 - (N : ℂ) ^ (1 - s - (j : ℂ)) -
      z * (Real.log (N : ℝ) : ℂ) * (N : ℂ) ^ (1 - s - (j : ℂ))) / z ^ 2
  field_simp [hz]
  ring

lemma mellinPowerLogIntegral_eq (N j : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < (s + (j : ℂ) - 1).re) :
    mellinPowerLogIntegral N j s =
      (1 - (N : ℂ) ^ (1 - s - (j : ℂ)) -
        (s + (j : ℂ) - 1) * (Real.log (N : ℝ) : ℂ) *
          (N : ℂ) ^ (1 - s - (j : ℂ))) /
        (s + (j : ℂ) - 1) ^ 2 := by
  apply mellinPowerLogIntegral_eq_of_ne N j hN
  intro h
  have hh := hs
  rw [h] at hh
  norm_num at hh

lemma secondClassFinitePartMellin_eq_closed (N J : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hs : 1 < s.re) :
    secondClassFinitePartMellin N J s =
      (∑ j ∈ Finset.range (J + 1), E1momentCoeff N j *
        (-(M1U (paramP N : ℝ) : ℂ) *
            ((1 - (N : ℂ) ^ (1 - s - (j : ℂ)) -
              (s + (j : ℂ) - 1) * (Real.log (N : ℝ) : ℂ) *
                (N : ℂ) ^ (1 - s - (j : ℂ))) /
              (s + (j : ℂ) - 1) ^ 2) +
          (constC0 : ℂ) *
            ((1 - (N : ℂ) ^ (1 - s - (j : ℂ))) /
              (s + (j : ℂ) - 1)))) +
      (∑ j ∈ Finset.range (J + 1), L3momentCoeff N j *
        (-logMellinF N j s -
            ((1 - (N : ℂ) ^ (1 - s - (j : ℂ))) /
              (s + (j : ℂ) - 1)) / (logN N : ℂ) +
          (constC3 : ℂ) *
            ((1 - (N : ℂ) ^ ((-(j : ℝ) : ℝ) - s)) /
              (s + (j : ℂ))))) := by
  have hj : ∀ j : ℕ, 0 < (s + (j : ℂ) - 1).re := by
    intro j
    simp only [add_re, natCast_re, sub_re, one_re]
    have hjnonneg : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  unfold secondClassFinitePartMellin
  simp_rw [mellinPowerLogIntegral_eq N _ hN (hj _),
    mellinPowerIntegral_eq N _ (hj _), mellinPowerNextIntegral_eq N _ (hj _)]
  simp_rw [show ∀ j : ℕ, (((1 : ℝ) - (j : ℝ) : ℝ) : ℂ) - s =
      1 - s - (j : ℂ) by intro j; push_cast; ring]

lemma secondClassFinitePartMellin_eq_closed_of_ne (N J : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hz : ∀ j : ℕ, s + (j : ℂ) - 1 ≠ 0)
    (hw : ∀ j : ℕ, s + (j : ℂ) ≠ 0) :
    secondClassFinitePartMellin N J s =
      (∑ j ∈ Finset.range (J + 1), E1momentCoeff N j *
        (-(M1U (paramP N : ℝ) : ℂ) *
            ((1 - (N : ℂ) ^ (1 - s - (j : ℂ)) -
              (s + (j : ℂ) - 1) * (Real.log (N : ℝ) : ℂ) *
                (N : ℂ) ^ (1 - s - (j : ℂ))) /
              (s + (j : ℂ) - 1) ^ 2) +
          (constC0 : ℂ) *
            ((1 - (N : ℂ) ^ (1 - s - (j : ℂ))) /
              (s + (j : ℂ) - 1)))) +
      (∑ j ∈ Finset.range (J + 1), L3momentCoeff N j *
        (-logMellinF N j s -
            ((1 - (N : ℂ) ^ (1 - s - (j : ℂ))) /
              (s + (j : ℂ) - 1)) / (logN N : ℂ) +
          (constC3 : ℂ) *
            ((1 - (N : ℂ) ^ (-s - (j : ℂ))) /
              (s + (j : ℂ))))) := by
  unfold secondClassFinitePartMellin
  simp_rw [mellinPowerLogIntegral_eq_of_ne N _ hN (hz _),
    mellinPowerIntegral_eq_of_ne N _ hN (hz _),
    mellinPowerNextIntegral_eq_of_ne N _ hN (hw _)]

lemma secondClassFinitePartMellin_eq_closed_of_re_zero (N J : ℕ) (hN : 1 ≤ N)
    {s : ℂ} (hs : s.re = 0) (hs0 : s ≠ 0) :
    secondClassFinitePartMellin N J s =
      (∑ j ∈ Finset.range (J + 1), E1momentCoeff N j *
        (-(M1U (paramP N : ℝ) : ℂ) *
            ((1 - (N : ℂ) ^ (1 - s - (j : ℂ)) -
              (s + (j : ℂ) - 1) * (Real.log (N : ℝ) : ℂ) *
                (N : ℂ) ^ (1 - s - (j : ℂ))) /
              (s + (j : ℂ) - 1) ^ 2) +
          (constC0 : ℂ) *
            ((1 - (N : ℂ) ^ (1 - s - (j : ℂ))) /
              (s + (j : ℂ) - 1)))) +
      (∑ j ∈ Finset.range (J + 1), L3momentCoeff N j *
        (-logMellinF N j s -
            ((1 - (N : ℂ) ^ (1 - s - (j : ℂ))) /
              (s + (j : ℂ) - 1)) / (logN N : ℂ) +
          (constC3 : ℂ) *
            ((1 - (N : ℂ) ^ (-s - (j : ℂ))) /
              (s + (j : ℂ))))) := by
  apply secondClassFinitePartMellin_eq_closed_of_ne N J hN
  · intro j h
    have hr := congrArg Complex.re h
    simp only [add_re, natCast_re, sub_re, one_re, hs, zero_add] at hr
    norm_num at hr
    have hj : (j : ℝ) = 1 := sub_eq_zero.mp hr
    have hj' : j = 1 := by exact_mod_cast hj
    subst j
    apply hs0
    simpa using h
  · intro j h
    have hr := congrArg Complex.re h
    simp only [add_re, natCast_re, hs, zero_add] at hr
    norm_num at hr
    have hj' : j = 0 := hr
    subst j
    apply hs0
    simpa using h

lemma norm_E1moment_le (N j : ℕ) (hN : 1 < N) :
    ‖(E1moment N j : ℂ)‖ ≤ (N : ℝ) ^ (j + 1) := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  calc
    |∑ n ∈ Finset.Icc 1 N,
        (if n.Prime then weight N n else 0) * (n : ℝ) ^ j| ≤
        ∑ n ∈ Finset.Icc 1 N,
          |(if n.Prime then weight N n else 0) * (n : ℝ) ^ j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, (N : ℝ) ^ j := by
      apply Finset.sum_le_sum
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      simp only [abs_mul, abs_of_nonneg
        (show 0 ≤ (n : ℝ) ^ j from pow_nonneg (Nat.cast_nonneg n) j)]
      by_cases hp : n.Prime
      · simp only [if_pos hp]
        have hw : ‖rhoWeight N n‖ ≤ 1 := abs_rhoWeight_le_one N n hn1 hnN hN
        have hw' : |weight N n| ≤ 1 := by
          simpa [rhoWeight, hp, Complex.norm_real, Real.norm_eq_abs] using hw
        calc
          |weight N n| * (n : ℝ) ^ j ≤ 1 * (N : ℝ) ^ j := by
            gcongr
          _ = (N : ℝ) ^ j := one_mul _
      · simp [hp]
    _ = (N : ℝ) ^ (j + 1) := by
      simp [pow_succ, mul_comm]

lemma norm_L3moment_le (N j : ℕ) (hN : 1 < N) :
    ‖(L3moment N j : ℂ)‖ ≤ (N : ℝ) ^ (j + 2) * Real.log ((N : ℝ) + 1) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt hN
  have hlog : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  rw [Complex.norm_real, Real.norm_eq_abs]
  calc
    |∑ n ∈ Finset.Icc 1 N, vaughanLambda3 N n * (n : ℝ) ^ j| ≤
        ∑ n ∈ Finset.Icc 1 N, |vaughanLambda3 N n * (n : ℝ) ^ j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, (N : ℝ) ^ (j + 1) * Real.log ((N : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      simp only [abs_mul, abs_of_nonneg
        (show 0 ≤ (n : ℝ) ^ j from pow_nonneg (Nat.cast_nonneg n) j)]
      have hv := vaughanLambda3_bound N n
      have hd : (n.divisors.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.card_divisors_le_self n
      have hl : Real.log (((n + 1 : ℕ)) : ℝ) ≤ Real.log ((N : ℝ) + 1) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast Nat.add_le_add_right hnN 1
      calc
        |vaughanLambda3 N n| * (n : ℝ) ^ j ≤
            ((n.divisors.card : ℝ) * Real.log (((n + 1 : ℕ)) : ℝ)) * (n : ℝ) ^ j :=
          mul_le_mul_of_nonneg_right hv (pow_nonneg (Nat.cast_nonneg n) j)
        _ ≤ ((n : ℝ) * Real.log ((N : ℝ) + 1)) * (n : ℝ) ^ j := by
          gcongr
        _ = (n : ℝ) ^ (j + 1) * Real.log ((N : ℝ) + 1) := by
          rw [pow_succ]
          ring
        _ ≤ (N : ℝ) ^ (j + 1) * Real.log ((N : ℝ) + 1) := by
          gcongr
    _ = (N : ℝ) ^ (j + 2) * Real.log ((N : ℝ) + 1) := by
      simp [pow_succ, mul_comm, mul_assoc]

lemma norm_E1momentCoeff_le (N j : ℕ) (hN : 1 < N) :
    ‖E1momentCoeff N j‖ ≤ (N : ℝ) ^ (j + 1) / (Nat.factorial j : ℝ) := by
  have hf : 0 < (Nat.factorial j : ℝ) := by positivity
  calc
    ‖E1momentCoeff N j‖ =
        (1 / (Nat.factorial j : ℝ)) * ‖(E1moment N j : ℂ)‖ := by
      simp [E1momentCoeff, norm_pow]
    _ ≤ (1 / (Nat.factorial j : ℝ)) * (N : ℝ) ^ (j + 1) :=
      mul_le_mul_of_nonneg_left (norm_E1moment_le N j hN) (by positivity)
    _ = (N : ℝ) ^ (j + 1) / (Nat.factorial j : ℝ) := by ring

lemma norm_L3momentCoeff_le (N j : ℕ) (hN : 1 < N) :
    ‖L3momentCoeff N j‖ ≤
      (N : ℝ) ^ (j + 2) * Real.log ((N : ℝ) + 1) / (Nat.factorial j : ℝ) := by
  have hf : 0 < (Nat.factorial j : ℝ) := by positivity
  calc
    ‖L3momentCoeff N j‖ =
        (1 / (Nat.factorial j : ℝ)) * ‖(L3moment N j : ℂ)‖ := by
      simp [L3momentCoeff, norm_pow]
    _ ≤ (1 / (Nat.factorial j : ℝ)) *
        ((N : ℝ) ^ (j + 2) * Real.log ((N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (norm_L3moment_le N j hN) (by positivity)
    _ = (N : ℝ) ^ (j + 2) * Real.log ((N : ℝ) + 1) /
        (Nat.factorial j : ℝ) := by ring

lemma mellinPowerIntegral_norm_le_of_re_zero (N j : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hs : s.re = 0) : ‖mellinPowerIntegral N j s‖ ≤ (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have ha : 1 / (N : ℝ) ≤ (1 : ℝ) := (div_le_one hNpos).2 hN1
  have hlen : |(1 : ℝ) - 1 / (N : ℝ)| ≤ 1 := by
    have hdiv : 0 ≤ 1 / (N : ℝ) := by positivity
    rw [abs_of_nonneg (by linarith)]
    linarith
  unfold mellinPowerIntegral
  calc
    ‖∫ t in (1 / (N : ℝ))..(1 : ℝ), (t : ℂ) ^ (s + (j : ℂ) - 2)‖ ≤
        (N : ℝ) ^ 2 * |(1 : ℝ) - 1 / (N : ℝ)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le ha] at ht
      have htpos : 0 < t := lt_of_lt_of_le (one_div_pos.mpr hNpos) ht.1.le
      have ht1 : t ≤ 1 := ht.2
      have hlow : 1 / (N : ℝ) ≤ t := ht.1.le
      rw [Complex.norm_cpow_eq_rpow_re_of_pos htpos]
      simp only [add_re, sub_re, natCast_re, hs, zero_add]
      calc
        t ^ ((j : ℝ) - 2) ≤ t ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge htpos ht1 (by
            have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
            linarith)
        _ ≤ (1 / (N : ℝ)) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hNpos) hlow (by norm_num)
        _ = (N : ℝ) ^ 2 := by
          rw [Real.rpow_neg (by positivity : 0 ≤ 1 / (N : ℝ)), Real.rpow_two]
          simp
    _ ≤ (N : ℝ) ^ 2 := by
      have hC : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
      nlinarith

lemma mellinPowerNextIntegral_norm_le_of_re_zero (N j : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hs : s.re = 0) : ‖mellinPowerNextIntegral N j s‖ ≤ (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have ha : 1 / (N : ℝ) ≤ (1 : ℝ) := (div_le_one hNpos).2 hN1
  have hlen : |(1 : ℝ) - 1 / (N : ℝ)| ≤ 1 := by
    have hdiv : 0 ≤ 1 / (N : ℝ) := by positivity
    rw [abs_of_nonneg (by linarith)]
    linarith
  unfold mellinPowerNextIntegral
  calc
    ‖∫ t in (1 / (N : ℝ))..(1 : ℝ), (t : ℂ) ^ (s + (j : ℂ) - 1)‖ ≤
        (N : ℝ) * |(1 : ℝ) - 1 / (N : ℝ)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le ha] at ht
      have htpos : 0 < t := lt_of_lt_of_le (one_div_pos.mpr hNpos) ht.1.le
      have ht1 : t ≤ 1 := ht.2
      have hlow : 1 / (N : ℝ) ≤ t := ht.1.le
      rw [Complex.norm_cpow_eq_rpow_re_of_pos htpos]
      simp only [add_re, sub_re, natCast_re, hs, zero_add]
      calc
        t ^ ((j : ℝ) - 1) ≤ t ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge htpos ht1 (by
            have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
            linarith)
        _ ≤ (1 / (N : ℝ)) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hNpos) hlow (by norm_num)
        _ = (N : ℝ) := by rw [Real.rpow_neg_one]; simp
    _ ≤ (N : ℝ) := by
      have hC : 0 ≤ (N : ℝ) := hNpos.le
      nlinarith

lemma mellinPowerLogIntegral_norm_le_of_re_zero (N j : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hs : s.re = 0) : ‖mellinPowerLogIntegral N j s‖ ≤ (N : ℝ) ^ 3 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have ha : 1 / (N : ℝ) ≤ (1 : ℝ) := (div_le_one hNpos).2 hN1
  have hlen : |(1 : ℝ) - 1 / (N : ℝ)| ≤ 1 := by
    have hdiv : 0 ≤ 1 / (N : ℝ) := by positivity
    rw [abs_of_nonneg (by linarith)]
    linarith
  unfold mellinPowerLogIntegral
  calc
    ‖∫ t in (1 / (N : ℝ))..(1 : ℝ),
        (t : ℂ) ^ (s + (j : ℂ) - 2) * (Real.log (1 / t) : ℂ)‖ ≤
        (N : ℝ) ^ 3 * |(1 : ℝ) - 1 / (N : ℝ)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le ha] at ht
      have htpos : 0 < t := lt_of_lt_of_le (one_div_pos.mpr hNpos) ht.1.le
      have ht1 : t ≤ 1 := ht.2
      have hlow : 1 / (N : ℝ) ≤ t := ht.1.le
      have hlog0 : 0 ≤ Real.log (1 / t) := by
        apply Real.log_nonneg
        exact (le_div_iff₀ htpos).2 (by simpa using ht1)
      have hlog : Real.log (1 / t) ≤ (N : ℝ) := by
        calc
          Real.log (1 / t) ≤ 1 / t - 1 :=
            Real.log_le_sub_one_of_pos (one_div_pos.mpr htpos)
          _ ≤ 1 / t := by linarith
          _ ≤ (N : ℝ) := by
            exact (div_le_iff₀ htpos).2 (by
              have := (div_le_iff₀ hNpos).1 hlow
              simpa [mul_comm] using this)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0]
      simp only [add_re, sub_re, natCast_re, hs, zero_add]
      have hpow : t ^ ((j : ℝ) - 2) ≤ (N : ℝ) ^ 2 := by
        calc
          t ^ ((j : ℝ) - 2) ≤ t ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge htpos ht1 (by
              have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
              linarith)
          _ ≤ (1 / (N : ℝ)) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hNpos) hlow (by norm_num)
          _ = (N : ℝ) ^ 2 := by
            rw [Real.rpow_neg (by positivity : 0 ≤ 1 / (N : ℝ)), Real.rpow_two]
            simp
      calc
        t ^ ((j : ℝ) - 2) * Real.log (1 / t) ≤ (N : ℝ) ^ 2 * (N : ℝ) := by
          gcongr
        _ = (N : ℝ) ^ 3 := by ring
    _ ≤ (N : ℝ) ^ 3 := by
      have hC : 0 ≤ (N : ℝ) ^ 3 := by positivity
      nlinarith

lemma norm_secondClassFinitePartTerm_le_of_re_zero (N j : ℕ) (hN : 1 < N)
    {s : ℂ} (hs : s.re = 0) :
    ‖E1momentCoeff N j *
        (-(M1U (paramP N : ℝ) : ℂ) * mellinPowerLogIntegral N j s +
          (constC0 : ℂ) * mellinPowerIntegral N j s) +
      L3momentCoeff N j *
        (-logMellinF N j s - mellinPowerIntegral N j s / (logN N : ℂ) +
          (constC3 : ℂ) * mellinPowerNextIntegral N j s)‖ ≤
      ‖E1momentCoeff N j‖ *
          (‖(M1U (paramP N : ℝ) : ℂ)‖ * (N : ℝ) ^ 3 +
            ‖(constC0 : ℂ)‖ * (N : ℝ) ^ 2) +
      ‖L3momentCoeff N j‖ *
          (‖logMellinF N j s‖ + (N : ℝ) ^ 2 / Real.log (N : ℝ) +
            ‖(constC3 : ℂ)‖ * (N : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hlogC : ‖(logN N : ℂ)‖ = Real.log (N : ℝ) := by
    change ‖(Real.log (N : ℝ) : ℂ)‖ = Real.log (N : ℝ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog]
  have hE := mellinPowerLogIntegral_norm_le_of_re_zero N j (le_of_lt hN) hs
  have hP := mellinPowerIntegral_norm_le_of_re_zero N j (le_of_lt hN) hs
  have hQ := mellinPowerNextIntegral_norm_le_of_re_zero N j (le_of_lt hN) hs
  calc
    _ ≤ ‖E1momentCoeff N j *
          (-(M1U (paramP N : ℝ) : ℂ) * mellinPowerLogIntegral N j s +
            (constC0 : ℂ) * mellinPowerIntegral N j s)‖ +
        ‖L3momentCoeff N j *
          (-logMellinF N j s - mellinPowerIntegral N j s / (logN N : ℂ) +
            (constC3 : ℂ) * mellinPowerNextIntegral N j s)‖ := norm_add_le _ _
    _ ≤ ‖E1momentCoeff N j‖ *
          (‖-(M1U (paramP N : ℝ) : ℂ)‖ * ‖mellinPowerLogIntegral N j s‖ +
            ‖(constC0 : ℂ)‖ * ‖mellinPowerIntegral N j s‖) +
        ‖L3momentCoeff N j‖ *
          (‖-logMellinF N j s‖ +
            ‖mellinPowerIntegral N j s / (logN N : ℂ)‖ +
            ‖(constC3 : ℂ)‖ * ‖mellinPowerNextIntegral N j s‖) := by
      gcongr
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add
            (norm_mul_le _ _) (norm_mul_le _ _))) (norm_nonneg _)
      · rw [norm_mul, norm_div]
        exact mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add
            ((norm_sub_le _ _).trans (by rw [norm_div]))
            (norm_mul_le _ _))) (norm_nonneg _)
    _ ≤ _ := by
      simp only [norm_neg, norm_div, hlogC]
      gcongr

lemma norm_secondClassFinitePartMellin_le_of_re_zero (N J : ℕ) (hN : 1 < N)
    {s : ℂ} (hs : s.re = 0) :
    ‖secondClassFinitePartMellin N J s‖ ≤
      (∑ j ∈ Finset.range (J + 1), ‖E1momentCoeff N j‖ *
          (‖(M1U (paramP N : ℝ) : ℂ)‖ * (N : ℝ) ^ 3 +
            ‖(constC0 : ℂ)‖ * (N : ℝ) ^ 2)) +
      (∑ j ∈ Finset.range (J + 1), ‖L3momentCoeff N j‖ *
          (‖logMellinF N j s‖ + (N : ℝ) ^ 2 / Real.log (N : ℝ) +
            ‖(constC3 : ℂ)‖ * (N : ℝ))) := by
  unfold secondClassFinitePartMellin
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range (J + 1),
        ‖E1momentCoeff N j *
            (-(M1U (paramP N : ℝ) : ℂ) * mellinPowerLogIntegral N j s +
              (constC0 : ℂ) * mellinPowerIntegral N j s) +
          L3momentCoeff N j *
            (-logMellinF N j s - mellinPowerIntegral N j s / (logN N : ℂ) +
              (constC3 : ℂ) * mellinPowerNextIntegral N j s)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (J + 1),
        (‖E1momentCoeff N j‖ *
          (‖(M1U (paramP N : ℝ) : ℂ)‖ * (N : ℝ) ^ 3 +
            ‖(constC0 : ℂ)‖ * (N : ℝ) ^ 2) +
        ‖L3momentCoeff N j‖ *
          (‖logMellinF N j s‖ + (N : ℝ) ^ 2 / Real.log (N : ℝ) +
            ‖(constC3 : ℂ)‖ * (N : ℝ))) :=
      Finset.sum_le_sum fun j _ => norm_secondClassFinitePartTerm_le_of_re_zero N j hN hs
    _ = _ := Finset.sum_add_distrib

noncomputable def logMellinLeftBound (N j : ℕ) (s : ℂ) : ℝ :=
  if j = 0 then
    2 + (‖s + (j : ℂ) - 1‖ + 1) * (N : ℝ) +
      2 * Real.log (1 + (‖s + (j : ℂ) - 1‖ + 1) * Real.log (N : ℝ))
  else
    2 + 2 * Real.log (1 + (‖s + (j : ℂ) - 1‖ + 1) * Real.log (N : ℝ))

lemma norm_logMellinF_le_left (N j : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : s.re = 0) :
    ‖logMellinF N j s‖ ≤ logMellinLeftBound N j s := by
  by_cases hj : j = 0
  · rw [logMellinLeftBound, if_pos hj]
    refine norm_logMellinF_le_of_re_ge_neg_one N j hN ?_
    subst hj
    simp [Complex.sub_re, hs]
  · rw [logMellinLeftBound, if_neg hj]
    refine norm_logMellinF_le_of_re_nonneg N j hN ?_
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
    have hre : (s + (j : ℂ) - 1).re = (j : ℝ) - 1 := by
      simp [Complex.add_re, Complex.sub_re, hs]
    rw [hre]
    exact sub_nonneg.mpr (by exact_mod_cast hj1)

lemma norm_secondClassFinitePartMellin_le_sharp_of_re_zero (N J : ℕ) (hN : 1 < N)
    {s : ℂ} (hs : s.re = 0) :
    ‖secondClassFinitePartMellin N J s‖ ≤
      (∑ j ∈ Finset.range (J + 1), ‖E1momentCoeff N j‖ *
          (‖(M1U (paramP N : ℝ) : ℂ)‖ * (N : ℝ) ^ 3 +
            ‖(constC0 : ℂ)‖ * (N : ℝ) ^ 2)) +
      (∑ j ∈ Finset.range (J + 1), ‖L3momentCoeff N j‖ *
          (logMellinLeftBound N j s + (N : ℝ) ^ 2 / Real.log (N : ℝ) +
            ‖(constC3 : ℂ)‖ * (N : ℝ))) := by
  refine (norm_secondClassFinitePartMellin_le_of_re_zero N J hN hs).trans ?_
  apply add_le_add
  · exact le_rfl
  · apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [add_assoc] using add_le_add_left
      (norm_logMellinF_le_left N j (Nat.le_of_lt hN) hs)
      ((N : ℝ) ^ 2 / Real.log (N : ℝ) + ‖(constC3 : ℂ)‖ * (N : ℝ))

lemma norm_secondClassFinitePartMellin_le_explicit_of_re_zero (N J : ℕ) (hN : 1 < N)
    {s : ℂ} (hs : s.re = 0) :
    ‖secondClassFinitePartMellin N J s‖ ≤
      (∑ j ∈ Finset.range (J + 1), ‖E1momentCoeff N j‖ *
          (‖(M1U (paramP N : ℝ) : ℂ)‖ * (N : ℝ) ^ 3 +
            ‖(constC0 : ℂ)‖ * (N : ℝ) ^ 2)) +
      (∑ j ∈ Finset.range (J + 1), ‖L3momentCoeff N j‖ *
          ((Real.exp ((‖s + (j : ℂ) - 1‖ + 1) * Real.log (N : ℝ)) + 1) *
              (‖s + (j : ℂ) - 1‖ + 1) * Real.log (N : ℝ) +
            (N : ℝ) ^ 2 / Real.log (N : ℝ) +
            ‖(constC3 : ℂ)‖ * (N : ℝ))) := by
  refine (norm_secondClassFinitePartMellin_le_of_re_zero N J hN hs).trans ?_
  apply add_le_add
  · exact le_rfl
  · apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [add_assoc] using add_le_add_left
      (norm_logMellinF_le_general N j (Nat.le_of_lt hN) s)
      ((N : ℝ) ^ 2 / Real.log (N : ℝ) + ‖(constC3 : ℂ)‖ * (N : ℝ))

end
