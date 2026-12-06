import Goldbach.PerronCoefficientContour

open Complex MeasureTheory intervalIntegral Filter Set
open scoped Real NNReal ENNReal Topology Interval BigOperators

noncomputable section

set_option maxHeartbeats 2400000

noncomputable def coefficientHorizontalPair (f : ℂ → ℂ) (b T : ℝ) : ℂ :=
  -horizSeg f (-T) (-Real.sqrt T) b + horizSeg f T (-Real.sqrt T) b

lemma coefficientIntervalIntegrable_finset_sum {ι : Type*} (S : Finset ι)
    (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ S, f i x) volume a b := by
  classical
  revert hf
  refine Finset.induction_on S ?_ ?_
  · intro hf
    simp
  · intro i S hi ih hf
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i S)
    have hfS : IntervalIntegrable (fun x => ∑ j ∈ S, f j x) volume a b :=
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using hfi.add hfS

lemma coefficientHorizontalPair_add (f g : ℂ → ℂ) (b T : ℝ)
    (hfbot : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) volume (-Real.sqrt T) b)
    (hftop : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + T * I)) volume (-Real.sqrt T) b)
    (hgbot : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) volume (-Real.sqrt T) b)
    (hgtop : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + T * I)) volume (-Real.sqrt T) b) :
    coefficientHorizontalPair (fun s => f s + g s) b T =
      coefficientHorizontalPair f b T + coefficientHorizontalPair g b T := by
  unfold coefficientHorizontalPair
  rw [horizSeg_add f g (-T) (-Real.sqrt T) b hfbot hgbot,
    horizSeg_add f g T (-Real.sqrt T) b hftop hgtop]
  ring

lemma coefficientHorizontalPair_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (b T : ℝ)
    (hbot : ∀ i ∈ S, IntervalIntegrable
      (fun x : ℝ => f i ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) volume (-Real.sqrt T) b)
    (htop : ∀ i ∈ S, IntervalIntegrable
      (fun x : ℝ => f i ((x : ℂ) + T * I)) volume (-Real.sqrt T) b) :
    coefficientHorizontalPair (fun s => ∑ i ∈ S, f i s) b T =
      ∑ i ∈ S, coefficientHorizontalPair (f i) b T := by
  unfold coefficientHorizontalPair
  rw [horizSeg_finset_sum S f (-T) (-Real.sqrt T) b hbot,
    horizSeg_finset_sum S f T (-Real.sqrt T) b htop]
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib]

lemma coefficientSimplePole_horizontal_uniform (M : ℕ) (hM : 2 ≤ M)
    (c w : ℂ) (b : ℝ) (hb : 1 ≤ b) (hb3 : b ≤ 3) (hw : 0 ≤ w.re) (hwb : w.re < b)
    (T : ℝ) (hT4 : 4 ≤ T) (hTim : 2 * |w.im| ≤ T) :
    ‖coefficientHorizontalPair (fun s => c * centeredCoeffPhi M s / (s - w)) b T‖ ≤
      16 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T := by
  have hTpos : 0 < T := by linarith
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hs1 : 1 ≤ Real.sqrt T := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ T by linarith)
    simpa using h
  have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hTpos.le
  have hC : 0 ≤ ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) := by positivity
  have hden1 : T / 2 ≤ |T - w.im| := by
    have h1 : T - |w.im| ≤ T - w.im := by linarith [le_abs_self w.im]
    exact (by linarith : T / 2 ≤ T - |w.im|).trans (h1.trans (le_abs_self _))
  have hden2 : T / 2 ≤ |-T - w.im| := by
    rw [show -T - w.im = -(T + w.im) by ring, abs_neg]
    have h1 : T - |w.im| ≤ T + w.im := by linarith [neg_abs_le w.im]
    exact (by linarith : T / 2 ≤ T - |w.im|).trans (h1.trans (le_abs_self _))
  have hlen : b + Real.sqrt T ≤ 4 * Real.sqrt T := by linarith
  have hratio4 : (4 * Real.sqrt T) / (T / 2) = 8 / Real.sqrt T := by
    rw [div_eq_div_iff (by positivity) hs.ne']
    nlinarith [hsq]
  have hterm1 : ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b + Real.sqrt T) / |T - w.im| ≤
      8 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T := by
    calc
      _ ≤ ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (4 * Real.sqrt T) / (T / 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hlen hC) (by positivity) hden1
      _ = (‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1)) *
          ((4 * Real.sqrt T) / (T / 2)) := by ring
      _ = 8 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T := by
        rw [hratio4]
        ring
  have hterm2 : ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b + Real.sqrt T) / |-T - w.im| ≤
      8 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T := by
    calc
      _ ≤ ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (4 * Real.sqrt T) / (T / 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hlen hC) (by positivity) hden2
      _ = (‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1)) *
          ((4 * Real.sqrt T) / (T / 2)) := by ring
      _ = 8 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T := by
        rw [hratio4]
        ring
  have hab : -Real.sqrt T ≤ b := by linarith [Real.sqrt_nonneg T]
  have htop : w.im ≠ T := by linarith [le_abs_self w.im]
  have hbottom : w.im ≠ -T := by linarith [neg_abs_le w.im]
  have ht := centeredCoeffPhi_horizSeg_pole_norm_le_sharp M c w 1 T (-Real.sqrt T) b hb hM
    (by norm_num) htop hab
  have hbt := centeredCoeffPhi_horizSeg_pole_norm_le_sharp M c w 1 (-T) (-Real.sqrt T) b hb hM
    (by norm_num) hbottom hab
  simp only [pow_one] at ht hbt
  unfold coefficientHorizontalPair
  calc
    _ ≤ ‖-(horizSeg (fun s => c * centeredCoeffPhi M s / (s - w)) (-T) (-Real.sqrt T) b)‖ +
        ‖horizSeg (fun s => c * centeredCoeffPhi M s / (s - w)) T (-Real.sqrt T) b‖ :=
      norm_add_le _ _
    _ ≤ (‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b - -Real.sqrt T) / |-T - w.im| +
        ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b - -Real.sqrt T) / |T - w.im|) := by
      simpa only [norm_neg, sub_neg_eq_add] using add_le_add hbt ht
    _ ≤ (8 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T +
        8 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T) := by
      simpa only [sub_neg_eq_add, add_div] using add_le_add hterm2 hterm1
    _ = _ := by ring

lemma coefficientDoublePole_horizontal_uniform (M : ℕ) (hM : 2 ≤ M)
    (c w : ℂ) (hw0 : w ≠ 0) (b : ℝ) (hb : 1 ≤ b) (hb3 : b ≤ 3)
    (hw : 0 ≤ w.re) (hwb : w.re < b) (T : ℝ) (hT4 : 4 ≤ T)
    (hTim : 2 * |w.im| ≤ T) :
    ‖coefficientHorizontalPair (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) b T‖ ≤
      32 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3 := by
  have hTpos : 0 < T := by linarith
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hs1 : 1 ≤ Real.sqrt T := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ T by linarith)
    simpa using h
  have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hTpos.le
  have hC : 0 ≤ ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) := by positivity
  have hden1 : T / 2 ≤ |T - w.im| := by
    have h1 : T - |w.im| ≤ T - w.im := by linarith [le_abs_self w.im]
    exact (by linarith : T / 2 ≤ T - |w.im|).trans (h1.trans (le_abs_self _))
  have hden2 : T / 2 ≤ |-T - w.im| := by
    rw [show -T - w.im = -(T + w.im) by ring, abs_neg]
    have h1 : T - |w.im| ≤ T + w.im := by linarith [neg_abs_le w.im]
    exact (by linarith : T / 2 ≤ T - |w.im|).trans (h1.trans (le_abs_self _))
  have hlen : b + Real.sqrt T ≤ 4 * Real.sqrt T := by linarith
  have hratio4sq : (4 * Real.sqrt T) / ((T / 2) ^ 2) =
      16 / (Real.sqrt T) ^ 3 := by
    rw [div_eq_div_iff (by positivity) (pow_ne_zero 3 hs.ne')]
    nlinarith [hsq]
  have hterm1 : ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b + Real.sqrt T) / |T - w.im| ^ 2 ≤
      16 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3 := by
    calc
      _ ≤ ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (4 * Real.sqrt T) / (T / 2) ^ 2 :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hlen hC) (by positivity) (by nlinarith [hden1])
      _ = (‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1)) *
          ((4 * Real.sqrt T) / ((T / 2) ^ 2)) := by ring
      _ = 16 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3 := by
        rw [hratio4sq]
        ring
  have hterm2 : ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b + Real.sqrt T) / |-T - w.im| ^ 2 ≤
      16 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3 := by
    calc
      _ ≤ ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (4 * Real.sqrt T) / (T / 2) ^ 2 :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hlen hC) (by positivity) (by nlinarith [hden2])
      _ = (‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1)) *
          ((4 * Real.sqrt T) / ((T / 2) ^ 2)) := by ring
      _ = 16 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3 := by
        rw [hratio4sq]
        ring
  have hab : -Real.sqrt T ≤ b := by linarith [Real.sqrt_nonneg T]
  have htop : w.im ≠ T := by linarith [le_abs_self w.im]
  have hbottom : w.im ≠ -T := by linarith [neg_abs_le w.im]
  have ht := centeredCoeffPhi_horizSeg_pole_norm_le_sharp M c w 2 T (-Real.sqrt T) b hb hM
    (by norm_num) htop hab
  have hbt := centeredCoeffPhi_horizSeg_pole_norm_le_sharp M c w 2 (-T) (-Real.sqrt T) b hb hM
    (by norm_num) hbottom hab
  unfold coefficientHorizontalPair
  calc
    _ ≤ ‖-(horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) (-T) (-Real.sqrt T) b)‖ +
        ‖horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) T (-Real.sqrt T) b‖ :=
      norm_add_le _ _
    _ ≤ (‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b - -Real.sqrt T) / |-T - w.im| ^ 2 +
        ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b - -Real.sqrt T) / |T - w.im| ^ 2) := by
      simpa only [norm_neg, sub_neg_eq_add] using add_le_add hbt ht
    _ ≤ (16 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3 +
        16 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3) := by
      simpa only [sub_neg_eq_add, add_div] using add_le_add hterm2 hterm1
    _ = _ := by ring

noncomputable def centeredCoeffPhiHorizontalBound (N M : ℕ) (b T : ℝ) : ℝ :=
  16 * (‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ +
      ‖(g0 : ℂ)‖) * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T +
  32 * (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ +
      ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖) *
        ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3 +
  (∑ ρ ∈ zetaZeros,
      16 * ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖ *
        ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T) +
  (∑ ρ ∈ zetaZeros,
      16 * ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ *
        ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T)

set_option maxHeartbeats 3000000 in
lemma centeredCoeffPhi_tildeD31_horizontal_uniform (N M : ℕ) (hM : 2 ≤ M)
    (b : ℝ) (hb2 : 2 < b) (hb3 : b ≤ 3) (T : ℝ) (hT4 : 4 ≤ T)
    (hTim : ∀ ρ ∈ zetaZeros, 2 * |ρ.im| ≤ T)
    (h2 : -Real.sqrt T < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧
      -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : -Real.sqrt T < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧
      -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, -Real.sqrt T < ρ.re ∧ ρ.re < b ∧
      -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros, -Real.sqrt T < (1 + ρ).re ∧ (1 + ρ).re < b ∧
      -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    ‖coefficientHorizontalPair (fun s => tildeD31 N s * centeredCoeffPhi M s) b T‖ ≤
      centeredCoeffPhiHorizontalBound N M b T := by
  let c1 : ℂ := -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))
  let c2 : ℂ := (M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)
  let c4 : ℂ := -(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)
  obtain ⟨ha2, hb2', hT12, hT22⟩ := h2
  obtain ⟨ha1, hb1, hT11, hT21⟩ := h1
  have hI1 := coefficientKernel_edge_integrable M c1 2 1 ha2 hb2' hT12 hT22
  have hI2 := coefficientKernel_edge_integrable M c2 2 2 ha2 hb2' hT12 hT22
  have hI3 := coefficientKernel_edge_integrable M (g0 : ℂ) 1 1 ha1 hb1 hT11 hT21
  have hI4 := coefficientKernel_edge_integrable M c4 1 2 ha1 hb1 hT11 hT21
  simp only [pow_one] at hI1 hI3
  have hI1b : IntervalIntegrable (fun x : ℝ => c1 * centeredCoeffPhi M (x + (-T) * I) /
      (x + (-T) * I - 2)) volume (-Real.sqrt T) b := by
    simpa only [Complex.ofReal_neg] using hI1.1
  have hI1t : IntervalIntegrable (fun x : ℝ => c1 * centeredCoeffPhi M (x + T * I) /
      (x + T * I - 2)) volume (-Real.sqrt T) b := hI1.2.1
  have hI2b : IntervalIntegrable (fun x : ℝ => c2 * centeredCoeffPhi M (x + (-T) * I) /
      (x + (-T) * I - 2) ^ 2) volume (-Real.sqrt T) b := by
    simpa only [Complex.ofReal_neg] using hI2.1
  have hI2t : IntervalIntegrable (fun x : ℝ => c2 * centeredCoeffPhi M (x + T * I) /
      (x + T * I - 2) ^ 2) volume (-Real.sqrt T) b := hI2.2.1
  have hI3b : IntervalIntegrable (fun x : ℝ => (g0 : ℂ) * centeredCoeffPhi M (x + (-T) * I) /
      (x + (-T) * I - 1)) volume (-Real.sqrt T) b := by
    simpa only [Complex.ofReal_neg] using hI3.1
  have hI3t : IntervalIntegrable (fun x : ℝ => (g0 : ℂ) * centeredCoeffPhi M (x + T * I) /
      (x + T * I - 1)) volume (-Real.sqrt T) b := hI3.2.1
  have hI4b : IntervalIntegrable (fun x : ℝ => c4 * centeredCoeffPhi M (x + (-T) * I) /
      (x + (-T) * I - 1) ^ 2) volume (-Real.sqrt T) b := by
    simpa only [Complex.ofReal_neg] using hI4.1
  have hI4t : IntervalIntegrable (fun x : ℝ => c4 * centeredCoeffPhi M (x + T * I) /
      (x + T * I - 1) ^ 2) volume (-Real.sqrt T) b := hI4.2.1
  have hp1 := coefficientSimplePole_horizontal_uniform M hM c1 2 b (by linarith) hb3
    (by norm_num) hb2' T hT4 (by norm_num; linarith)
  have hp2 := coefficientDoublePole_horizontal_uniform M hM c2 2 (by norm_num) b
    (by linarith) hb3 (by norm_num) hb2' T hT4 (by norm_num; linarith)
  have hp3 := coefficientSimplePole_horizontal_uniform M hM (g0 : ℂ) 1 b
    (by linarith) hb3 (by norm_num) (by norm_num; linarith) T hT4 (by norm_num; linarith)
  have hp4 := coefficientDoublePole_horizontal_uniform M hM c4 1 (by norm_num) b
    (by linarith) hb3 (by norm_num) (by norm_num; linarith) T hT4 (by norm_num; linarith)
  have hcongE : (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s) =
      ((fun s => c1 * centeredCoeffPhi M s / (s - 2)) +
        (fun s => c2 * centeredCoeffPhi M s / (s - 2) ^ 2)) +
        ((fun s => (g0 : ℂ) * centeredCoeffPhi M s / (s - 1)) +
          (fun s => c4 * centeredCoeffPhi M s / (s - 1) ^ 2)) := by
    funext s
    simp only [tildeD31_explicitPart, Pi.add_apply, add_mul, sub_mul,
      div_mul_eq_mul_div₀, div_eq_mul_inv, mul_inv, inv_pow]
    ring
  have hExp : ‖coefficientHorizontalPair
      (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s) b T‖ ≤
      16 * (‖c1‖ + ‖(g0 : ℂ)‖) * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T +
      32 * (‖c2‖ + ‖c4‖) * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3 := by
    rw [hcongE]
    change ‖coefficientHorizontalPair (fun s =>
      (c1 * centeredCoeffPhi M s / (s - 2) +
        c2 * centeredCoeffPhi M s / (s - 2) ^ 2) +
      ((g0 : ℂ) * centeredCoeffPhi M s / (s - 1) +
        c4 * centeredCoeffPhi M s / (s - 1) ^ 2)) b T‖ ≤ _
    rw [coefficientHorizontalPair_add
        (fun s => c1 * centeredCoeffPhi M s / (s - 2) +
          c2 * centeredCoeffPhi M s / (s - 2) ^ 2)
        (fun s => (g0 : ℂ) * centeredCoeffPhi M s / (s - 1) +
          c4 * centeredCoeffPhi M s / (s - 1) ^ 2) b T
        (by simpa only [Complex.ofReal_neg] using (hI1b.add hI2b))
        (hI1t.add hI2t)
        (by simpa only [Complex.ofReal_neg] using (hI3b.add hI4b))
        (hI3t.add hI4t)]
    rw [coefficientHorizontalPair_add
        (fun s => c1 * centeredCoeffPhi M s / (s - 2))
        (fun s => c2 * centeredCoeffPhi M s / (s - 2) ^ 2)
        b T (by simpa only [Complex.ofReal_neg] using hI1b) hI1t
        (by simpa only [Complex.ofReal_neg] using hI2b) hI2t]
    rw [coefficientHorizontalPair_add
        (fun s => (g0 : ℂ) * centeredCoeffPhi M s / (s - 1))
        (fun s => c4 * centeredCoeffPhi M s / (s - 1) ^ 2)
        b T (by simpa only [Complex.ofReal_neg] using hI3b) hI3t
        (by simpa only [Complex.ofReal_neg] using hI4b) hI4t]
    calc
      _ ≤ (‖coefficientHorizontalPair (fun s => c1 * centeredCoeffPhi M s / (s - 2)) b T‖ +
          ‖coefficientHorizontalPair (fun s => c2 * centeredCoeffPhi M s / (s - 2) ^ 2) b T‖) +
          (‖coefficientHorizontalPair (fun s => (g0 : ℂ) * centeredCoeffPhi M s / (s - 1)) b T‖ +
          ‖coefficientHorizontalPair (fun s => c4 * centeredCoeffPhi M s / (s - 1) ^ 2) b T‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ (16 * ‖c1‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T +
          32 * ‖c2‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3) +
          (16 * ‖(g0 : ℂ)‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T +
          32 * ‖c4‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3) :=
        add_le_add (add_le_add hp1 hp2) (add_le_add hp3 hp4)
      _ = _ := by ring
  have hIz : ∀ ρ ∈ zetaZeros,
      IntervalIntegrable (fun x : ℝ =>
        ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
          centeredCoeffPhi M (x + (-T) * I) / (x + (-T) * I - (1 + ρ)))
        volume (-Real.sqrt T) b ∧
      IntervalIntegrable (fun x : ℝ =>
        ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
          centeredCoeffPhi M (x + T * I) / (x + T * I - (1 + ρ)))
        volume (-Real.sqrt T) b := by
    intro ρ hρmem
    obtain ⟨ha, hb, hTl, hTr⟩ := h1ρ ρ hρmem
    have hi := coefficientKernel_edge_integrable M
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) (1 + ρ) 1 ha hb hTl hTr
    simp only [pow_one] at hi
    exact ⟨by simpa only [Complex.ofReal_neg] using hi.1, hi.2.1⟩
  have hIr : ∀ ρ ∈ zetaZeros,
      IntervalIntegrable (fun x : ℝ =>
        (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
          centeredCoeffPhi M (x + (-T) * I) / (x + (-T) * I - ρ))
        volume (-Real.sqrt T) b ∧
      IntervalIntegrable (fun x : ℝ =>
        (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
          centeredCoeffPhi M (x + T * I) / (x + T * I - ρ))
        volume (-Real.sqrt T) b := by
    intro ρ hρmem
    obtain ⟨ha, hb, hTl, hTr⟩ := hρ ρ hρmem
    have hi := coefficientKernel_edge_integrable M
      (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) ρ 1 ha hb hTl hTr
    simp only [pow_one] at hi
    exact ⟨by simpa only [Complex.ofReal_neg] using hi.1, hi.2.1⟩
  have hcongZ : (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s) =
      (fun s => ∑ ρ ∈ zetaZeros,
        ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
          centeredCoeffPhi M s / (s - (1 + ρ))) := by
    funext s
    simp only [tildeD31_zeroLayer, sub_sub, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ρ hρmem
    ring
  have hcongR : (fun s => tildeD31_rhoLayer N s * centeredCoeffPhi M s) =
      (fun s => ∑ ρ ∈ zetaZeros,
        (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
          centeredCoeffPhi M s / (s - ρ)) := by
    funext s
    simp only [tildeD31_rhoLayer, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ρ hρmem
    ring
  have hZero : ‖coefficientHorizontalPair
      (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s) b T‖ ≤
      ∑ ρ ∈ zetaZeros,
        16 * ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖ *
          ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T := by
    rw [hcongZ, coefficientHorizontalPair_finset_sum zetaZeros _ b T
      (fun ρ hρmem => by simpa only [Complex.ofReal_neg] using (hIz ρ hρmem).1)
      (fun ρ hρmem => (hIz ρ hρmem).2)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro ρ hρmem
    obtain ⟨ha, hb, hTl, hTr⟩ := h1ρ ρ hρmem
    exact coefficientSimplePole_horizontal_uniform M hM
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) (1 + ρ) b
      (by linarith) hb3
      (by simp only [Complex.add_re, Complex.one_re]
          linarith [(zetaZeros_strip ρ hρmem).1])
      (by simpa only [Complex.add_re, Complex.one_re] using hb)
      T hT4 (by simpa using hTim ρ hρmem)
  have hRho : ‖coefficientHorizontalPair
      (fun s => tildeD31_rhoLayer N s * centeredCoeffPhi M s) b T‖ ≤
      ∑ ρ ∈ zetaZeros,
        16 * ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ *
          ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T := by
    rw [hcongR, coefficientHorizontalPair_finset_sum zetaZeros _ b T
      (fun ρ hρmem => by simpa only [Complex.ofReal_neg] using (hIr ρ hρmem).1)
      (fun ρ hρmem => (hIr ρ hρmem).2)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro ρ hρmem
    obtain ⟨ha, hb, hTl, hTr⟩ := hρ ρ hρmem
    exact coefficientSimplePole_horizontal_uniform M hM
      (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) ρ b
      (by linarith) hb3 (zetaZeros_strip ρ hρmem).1.le hb T hT4 (hTim ρ hρmem)
  have hIeb : IntervalIntegrable (fun x : ℝ =>
      tildeD31_explicitPart N (x + ((-T : ℝ) : ℂ) * I) *
        centeredCoeffPhi M (x + ((-T : ℝ) : ℂ) * I))
      volume (-Real.sqrt T) b := by
    have h := by simpa only [Complex.ofReal_neg] using (hI1b.add hI2b).add (hI3b.add hI4b)
    convert h using 1
    ext x
    simpa only [Pi.add_apply, Complex.ofReal_neg] using
      congrFun hcongE (x + ((-T : ℝ) : ℂ) * I)
  have hIet : IntervalIntegrable (fun x : ℝ =>
      tildeD31_explicitPart N (x + T * I) * centeredCoeffPhi M (x + T * I))
      volume (-Real.sqrt T) b := by
    have h := (hI1t.add hI2t).add (hI3t.add hI4t)
    convert h using 1
    ext x
    simpa only [Pi.add_apply] using congrFun hcongE (x + T * I)
  have hIzb : IntervalIntegrable (fun x : ℝ =>
      tildeD31_zeroLayer N (x + ((-T : ℝ) : ℂ) * I) * centeredCoeffPhi M (x + ((-T : ℝ) : ℂ) * I))
      volume (-Real.sqrt T) b := by
    have h : IntervalIntegrable (fun x : ℝ => ∑ ρ ∈ zetaZeros,
        ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
          centeredCoeffPhi M (x + ((-T : ℝ) : ℂ) * I) /
            (x + ((-T : ℝ) : ℂ) * I - (1 + ρ))) volume (-Real.sqrt T) b := by
      apply coefficientIntervalIntegrable_finset_sum
      intro ρ hρmem
      simpa only [Complex.ofReal_neg] using (hIz ρ hρmem).1
    convert h using 1
    ext x
    simpa only [Complex.ofReal_neg] using congrFun hcongZ (x + ((-T : ℝ) : ℂ) * I)
  have hIzt : IntervalIntegrable (fun x : ℝ =>
      tildeD31_zeroLayer N (x + T * I) * centeredCoeffPhi M (x + T * I))
      volume (-Real.sqrt T) b := by
    have h := coefficientIntervalIntegrable_finset_sum zetaZeros
      (fun ρ x => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        centeredCoeffPhi M (x + T * I) / (x + T * I - (1 + ρ))) (-Real.sqrt T) b
      (fun ρ hρmem => (hIz ρ hρmem).2)
    convert h using 1
    ext x
    exact congrFun hcongZ _
  have hIrb : IntervalIntegrable (fun x : ℝ =>
      tildeD31_rhoLayer N (x + ((-T : ℝ) : ℂ) * I) * centeredCoeffPhi M (x + ((-T : ℝ) : ℂ) * I))
      volume (-Real.sqrt T) b := by
    have h : IntervalIntegrable (fun x : ℝ => ∑ ρ ∈ zetaZeros,
        (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
          centeredCoeffPhi M (x + ((-T : ℝ) : ℂ) * I) /
            (x + ((-T : ℝ) : ℂ) * I - ρ)) volume (-Real.sqrt T) b := by
      apply coefficientIntervalIntegrable_finset_sum
      intro ρ hρmem
      simpa only [Complex.ofReal_neg] using (hIr ρ hρmem).1
    convert h using 1
    ext x
    simpa only [Complex.ofReal_neg] using congrFun hcongR (x + ((-T : ℝ) : ℂ) * I)
  have hIrt : IntervalIntegrable (fun x : ℝ =>
      tildeD31_rhoLayer N (x + T * I) * centeredCoeffPhi M (x + T * I))
      volume (-Real.sqrt T) b := by
    have h := coefficientIntervalIntegrable_finset_sum zetaZeros
      (fun ρ x => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        centeredCoeffPhi M (x + T * I) / (x + T * I - ρ)) (-Real.sqrt T) b
      (fun ρ hρmem => (hIr ρ hρmem).2)
    convert h using 1
    ext x
    exact congrFun hcongR _
  have hcong : (fun s => tildeD31 N s * centeredCoeffPhi M s) =
      (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s +
        (tildeD31_zeroLayer N s * centeredCoeffPhi M s +
          tildeD31_rhoLayer N s * centeredCoeffPhi M s)) := by
    funext s
    rw [tildeD31_layer_decomp]
    ring
  rw [hcong]
  change ‖coefficientHorizontalPair (fun s =>
    tildeD31_explicitPart N s * centeredCoeffPhi M s +
      (tildeD31_zeroLayer N s * centeredCoeffPhi M s +
        tildeD31_rhoLayer N s * centeredCoeffPhi M s)) b T‖ ≤ _
  rw [coefficientHorizontalPair_add
      (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s)
      (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s +
        tildeD31_rhoLayer N s * centeredCoeffPhi M s) b T hIeb hIet
      (by simpa only [Complex.ofReal_neg] using (hIzb.add hIrb))
      (hIzt.add hIrt),
    coefficientHorizontalPair_add
      (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s)
      (fun s => tildeD31_rhoLayer N s * centeredCoeffPhi M s) b T hIzb hIzt hIrb hIrt]
  calc
    _ ≤ ‖coefficientHorizontalPair (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s) b T‖ +
        (‖coefficientHorizontalPair (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s) b T‖ +
        ‖coefficientHorizontalPair (fun s => tildeD31_rhoLayer N s * centeredCoeffPhi M s) b T‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ := by
      convert add_le_add (add_le_add hExp hZero) hRho using 1
      · rfl
      · ring
      · rfl

lemma centeredCoeffPhiHorizontalBound_eventually_le (N M : ℕ) (hM : 2 ≤ M)
    (hMU : ‖(M1U (paramP N : ℝ) : ℂ)‖ ≤ 1) (hL1 : 1 ≤ Real.log (N : ℝ))
    (b : ℝ) (hb2 : 2 ≤ b) (hb3 : b ≤ 3) (T : ℝ) (hT4 : 4 ≤ T) :
    centeredCoeffPhiHorizontalBound N M b T ≤
      80 * centeredCoeffPhiTruncationConstant ^ 2 *
        ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T := by
  let A : ℝ := centeredCoeffPhiTruncationConstant
  have hsum0 : 0 ≤ ∑ ρ ∈ zetaZeros,
      (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ + |constC3| * ‖(zetaZeroMult ρ : ℂ)‖) := by
    positivity
  have hbase0 : 0 ≤ 1 + (zetaZeros.card : ℝ) + |constC0| + |constC3| + |g0| := by
    positivity
  have hAbase : 1 + |constC0| + |constC3| + |g0| ≤ A := by
    dsimp [A, centeredCoeffPhiTruncationConstant]
    linarith
  have hAsum : (∑ ρ ∈ zetaZeros,
      (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ + |constC3| * ‖(zetaZeroMult ρ : ℂ)‖)) ≤ A := by
    calc
      _ ≤ (1 + (zetaZeros.card : ℝ) + |constC0| + |constC3| + |g0|) +
          ∑ ρ ∈ zetaZeros,
            (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ + |constC3| * ‖(zetaZeroMult ρ : ℂ)‖) :=
        le_add_of_nonneg_left hbase0
      _ = A := by dsimp [A, centeredCoeffPhiTruncationConstant]
  have hA1 : 1 ≤ A := by
    dsimp [A, centeredCoeffPhiTruncationConstant]
    linarith [hsum0, (Nat.cast_nonneg zetaZeros.card : (0 : ℝ) ≤ (zetaZeros.card : ℝ)),
      abs_nonneg constC0, abs_nonneg constC3, abs_nonneg g0]
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hLcast : (1 : ℝ) ≤ |Real.log (N : ℝ)| := by
    rw [abs_of_pos hLpos]
    exact hL1
  have hc1base : ‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ ≤
      1 + |constC0| := by
    calc
      _ = ‖(M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)‖ := norm_neg _
      _ ≤ ‖(M1U (paramP N : ℝ) : ℂ)‖ + ‖(constC0 : ℂ) / (logN N : ℂ)‖ :=
        norm_add_le _ _
      _ ≤ 1 + |constC0| := by
        apply add_le_add hMU
        rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs]
        simpa [logN] using div_le_div_of_nonneg_left (abs_nonneg (constC0 : ℝ))
          (by norm_num : (0 : ℝ) < 1) hLcast
  have hc2 : ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ ≤ 1 := by
    have hLnorm' : 0 < |Real.log (N : ℝ)| := by
      rw [abs_of_pos hLpos]
      exact hLpos
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs]
    have hMUnorm : |M1U (paramP N : ℝ)| ≤ 1 := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      exact hMU
    change |M1U (paramP N : ℝ)| / |Real.log (N : ℝ)| ≤ 1
    apply (div_le_one hLnorm').mpr
    calc
      |M1U (paramP N : ℝ)| ≤ 1 := hMUnorm
      _ ≤ |Real.log (N : ℝ)| := hLcast
  have hc4 : ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖ ≤ |constC3| := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left hMU (abs_nonneg (constC3 : ℝ))
  have hcs : ‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ +
      ‖(g0 : ℂ)‖ ≤ A := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ 1 + |constC0| + |g0| := add_le_add hc1base le_rfl
      _ ≤ A := by linarith [abs_nonneg constC3]
  have hcd : ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ +
      ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖ ≤ A := by
    calc
      _ ≤ 1 + |constC3| := add_le_add hc2 hc4
      _ ≤ A := by linarith [abs_nonneg constC0, abs_nonneg g0]
  have hz : (∑ ρ ∈ zetaZeros,
      ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖) ≤ A := by
    calc
      _ ≤ ∑ ρ ∈ zetaZeros,
          (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ + |constC3| * ‖(zetaZeroMult ρ : ℂ)‖) := by
        apply Finset.sum_le_sum
        intro ρ hmem
        have hρ0 : ρ ≠ 0 := by
          intro h0
          have hstrip := zetaZeros_strip ρ hmem
          rw [h0] at hstrip
          simp at hstrip
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        change ‖(zetaZeroMult ρ : ℂ)‖ / (|Real.log (N : ℝ)| * ‖ρ‖) ≤ _
        have hden : ‖ρ‖ ≤ |Real.log (N : ℝ)| * ‖ρ‖ := by
          nlinarith [norm_pos_iff.mpr hρ0]
        calc
          _ ≤ ‖(zetaZeroMult ρ : ℂ)‖ / (|Real.log (N : ℝ)| * ‖ρ‖) := le_rfl
          _ ≤ ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ :=
            div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.mpr hρ0) hden
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
      _ ≤ A := hAsum
  have hr : (∑ ρ ∈ zetaZeros, ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖) ≤ A := by
    calc
      _ ≤ ∑ ρ ∈ zetaZeros,
          (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ + |constC3| * ‖(zetaZeroMult ρ : ℂ)‖) := by
        apply Finset.sum_le_sum
        intro ρ hmem
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        have hnon : 0 ≤ ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ := by positivity
        linarith
      _ ≤ A := hAsum
  let Q : ℝ := ((M : ℝ) + 1 / 2) ^ (b - 1)
  let S : ℝ := Real.sqrt T
  have hT0 : 0 ≤ T := by linarith
  have hS0 : 0 < S := Real.sqrt_pos.mpr (by linarith)
  have hS1 : 1 ≤ S := by
    change 1 ≤ Real.sqrt T
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ T by linarith)
    simpa using h
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg (by positivity) _
  have hinvS3 : 1 / S ^ 3 ≤ 1 / S := by
    have hS3 : S ≤ S ^ 3 := by
      calc
        S = S * 1 := by ring
        _ ≤ S * S ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hS0.le
        _ = S ^ 3 := by ring
    exact (div_le_div_iff₀ (by positivity) hS0).mpr (by simpa using hS3)
  have hExp : 16 * (‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ +
          ‖(g0 : ℂ)‖) * Q / S +
      32 * (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ +
          ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖) * Q / S ^ 3 ≤
      48 * A * Q / S := by
    have h1 : 16 * (‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ +
          ‖(g0 : ℂ)‖) * Q / S ≤ 16 * A * Q / S := by gcongr
    have h2 : 32 * (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ +
          ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖) * Q / S ^ 3 ≤
        32 * A * Q / S := by
      calc
        _ ≤ 32 * A * Q / S ^ 3 := by gcongr
        _ ≤ 32 * A * Q / S := by
          have hh := mul_le_mul_of_nonneg_left hinvS3 (show 0 ≤ 32 * A * Q by positivity)
          simpa [div_eq_mul_inv, mul_assoc] using hh
    calc
      _ ≤ 16 * A * Q / S + 32 * A * Q / S := add_le_add h1 h2
      _ = _ := by ring
  have hz' : (∑ ρ ∈ zetaZeros,
      16 * ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖ * Q / S) ≤
      16 * A * Q / S := by
    calc
      _ = ∑ ρ ∈ zetaZeros,
          (16 * ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖) * (Q / S) := by
        apply Finset.sum_congr rfl
        intro ρ hρmem
        ring
      _ = 16 * (∑ ρ ∈ zetaZeros,
          ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖) * (Q / S) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 16 * A * (Q / S) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hz (by norm_num)) (div_nonneg hQ0 hS0.le)
      _ = _ := by ring
  have hr' : (∑ ρ ∈ zetaZeros,
      16 * ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ * Q / S) ≤
      16 * A * Q / S := by
    calc
      _ = ∑ ρ ∈ zetaZeros,
          (16 * ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖) * (Q / S) := by
        apply Finset.sum_congr rfl
        intro ρ hρmem
        ring
      _ = 16 * (∑ ρ ∈ zetaZeros,
          ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖) * (Q / S) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 16 * A * (Q / S) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hr (by norm_num)) (div_nonneg hQ0 hS0.le)
      _ = _ := by ring
  have hA0 : 0 ≤ A := by linarith
  unfold centeredCoeffPhiHorizontalBound
  change 16 * (‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ +
        ‖(g0 : ℂ)‖) * Q / S +
      32 * (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ +
        ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖) * Q / S ^ 3 +
      (∑ ρ ∈ zetaZeros,
        16 * ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖ * Q / S) +
      (∑ ρ ∈ zetaZeros,
        16 * ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ * Q / S) ≤ _
  change _ ≤ 80 * A ^ 2 * Q / S
  calc
    _ ≤ (48 * A * Q / S + 16 * A * Q / S) + 16 * A * Q / S :=
      add_le_add (add_le_add hExp hz') hr'
    _ = 80 * A * (Q / S) := by ring
    _ ≤ 80 * A * A * (Q / S) := by
      simpa only [mul_assoc, one_mul] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hA1 (div_nonneg hQ0 hS0.le))
        (mul_nonneg (show (0 : ℝ) ≤ 80 by norm_num) hA0)
    _ = _ := by ring

lemma centeredCoeffPhi_tildeD31_horizontal_paper (N M : ℕ) (hM : 2 ≤ M)
    (hN : 2 < N) (heps : 0 < perronEps N) (heps1 : perronEps N ≤ 1) :
    ‖coefficientHorizontalPair (fun s => tildeD31 N s * centeredCoeffPhi M s)
      (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N))‖ ≤
      centeredCoeffPhiHorizontalBound N M (2 + perronEps N / 2)
        ((N : ℝ) ^ (4 + perronEps N)) := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hN4nat : (3 : ℝ) ^ 4 ≤ (N : ℝ) ^ 4 := by gcongr
  norm_num at hN4nat
  have hN4 : (N : ℝ) ^ (4 : ℕ) ≤ (N : ℝ) ^ (4 + perronEps N) := by
    calc
      (N : ℝ) ^ (4 : ℕ) = (N : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast N 4).symm
      _ ≤ (N : ℝ) ^ (4 + perronEps N) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hT40 : 40 ≤ (N : ℝ) ^ (4 + perronEps N) := by linarith
  have hsqrt2 : 2 ≤ Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) := by
    have h := Real.sqrt_le_sqrt (by linarith : (4 : ℝ) ≤ (N : ℝ) ^ (4 + perronEps N))
    norm_num at h
    exact h
  have hb2 : (2 : ℂ).re < 2 + perronEps N / 2 := by
    norm_num
    linarith
  have hb1 : (1 : ℂ).re < 2 + perronEps N / 2 := by
    norm_num
    linarith
  have ha2 : -Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) < (2 : ℂ).re := by
    norm_num
    linarith
  have ha1 : -Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) < (1 : ℂ).re := by
    norm_num
    linarith
  have h2 : -Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) < (2 : ℂ).re ∧
      (2 : ℂ).re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (4 + perronEps N)) < (2 : ℂ).im ∧
      (2 : ℂ).im < (N : ℝ) ^ (4 + perronEps N) := by
    refine ⟨ha2, hb2, ?_, ?_⟩ <;> norm_num <;> linarith
  have h1 : -Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) < (1 : ℂ).re ∧
      (1 : ℂ).re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (4 + perronEps N)) < (1 : ℂ).im ∧
      (1 : ℂ).im < (N : ℝ) ^ (4 + perronEps N) := by
    refine ⟨ha1, hb1, ?_, ?_⟩ <;> norm_num <;> linarith
  have hρ : ∀ ρ ∈ zetaZeros,
      -Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) < ρ.re ∧
      ρ.re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (4 + perronEps N)) < ρ.im ∧
      ρ.im < (N : ℝ) ^ (4 + perronEps N) := by
    intro ρ hρmem
    have hstrip := zetaZeros_strip ρ hρmem
    have hheight := zetaZeros_im_abs_le_trunc hρmem
    have hheight' : |ρ.im| < (N : ℝ) ^ (4 + perronEps N) := by
      rw [zetaTruncRadius] at hheight
      linarith
    exact ⟨by linarith, by norm_num; linarith, by linarith [neg_abs_le ρ.im],
      by linarith [le_abs_self ρ.im]⟩
  have h1ρ : ∀ ρ ∈ zetaZeros,
      -Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) < (1 + ρ).re ∧
      (1 + ρ).re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (4 + perronEps N)) < (1 + ρ).im ∧
      (1 + ρ).im < (N : ℝ) ^ (4 + perronEps N) := by
    intro ρ hρmem
    have hstrip := zetaZeros_strip ρ hρmem
    have hheight := zetaZeros_im_abs_le_trunc hρmem
    have hheight' : |ρ.im| < (N : ℝ) ^ (4 + perronEps N) := by
      rw [zetaTruncRadius] at hheight
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.one_re]
      linarith
    · simp only [Complex.add_re, Complex.one_re]
      norm_num
      linarith
    · simpa only [Complex.add_im, Complex.one_im, zero_add] using
        (show -((N : ℝ) ^ (4 + perronEps N)) < ρ.im by
          linarith [neg_abs_le ρ.im])
    · simpa only [Complex.add_im, Complex.one_im, zero_add] using
        (show ρ.im < (N : ℝ) ^ (4 + perronEps N) by
          linarith [le_abs_self ρ.im])
  have hTim : ∀ ρ ∈ zetaZeros,
      2 * |ρ.im| ≤ (N : ℝ) ^ (4 + perronEps N) := by
    intro ρ hρmem
    have hheight := zetaZeros_im_abs_le_trunc hρmem
    rw [zetaTruncRadius] at hheight
    linarith
  exact centeredCoeffPhi_tildeD31_horizontal_uniform N M hM
    (2 + perronEps N / 2) (by linarith) (by linarith)
    ((N : ℝ) ^ (4 + perronEps N)) (by linarith) hTim h2 h1 hρ h1ρ

lemma centeredCoeffPhiHorizontalBound_paper_normalized_eventually (M : ℕ) (hM : 2 ≤ M) :
    ∀ᶠ N : ℕ in atTop, M ≤ N →
      centeredCoeffPhiHorizontalBound N M (2 + perronEps N / 2)
          ((N : ℝ) ^ (4 + perronEps N)) / ((N : ℝ) / Real.log (N : ℝ)) ≤
        544 * centeredCoeffPhiTruncationConstant ^ 2 * (Real.log (N : ℝ) / (N : ℝ)) := by
  have hLinf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hMlim : Tendsto (fun N : ℕ => M1U (paramP N : ℝ)) atTop (nhds 0) :=
    M1U_tendsto_zero_real.comp arcCutoff_tendsto_atTop
  have hMabs : Tendsto (fun N : ℕ => |M1U (paramP N : ℝ)|) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.norm_eq_abs, abs_zero] using
      (continuous_abs.tendsto (0 : ℝ)).comp hMlim
  filter_upwards [eventually_gt_atTop M, hMabs.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_perronEps_pos, eventually_perronEps_lt_one,
    eventually_gt_atTop (2 : ℕ), hLinf.eventually (eventually_ge_atTop (1 : ℝ))]
    with N hMN hMsmall hepspos hepslt hN2 hL1
  intro hMNle
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hMU : ‖(M1U (paramP N : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hMsmall.le
  have hN4 : (4 : ℝ) ≤ (N : ℝ) ^ (4 : ℝ) := by
    have hN4nat : (81 : ℝ) ≤ (N : ℝ) ^ (4 : ℕ) := by
      have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
      have hNsq : (9 : ℝ) ≤ (N : ℝ) ^ 2 := by
        calc
          (9 : ℝ) = 3 * 3 := by norm_num
          _ ≤ (N : ℝ) * (N : ℝ) :=
            mul_le_mul hN3R hN3R (by norm_num) (by linarith)
          _ = (N : ℝ) ^ 2 := by ring
      calc
        (81 : ℝ) = 9 * 9 := by norm_num
        _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ 2 :=
          mul_le_mul hNsq hNsq (by norm_num) (by linarith)
        _ = (N : ℝ) ^ 4 := by ring
    calc
      (4 : ℝ) ≤ 81 := by norm_num
      _ ≤ (N : ℝ) ^ (4 : ℕ) := hN4nat
      _ = (N : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast N 4).symm
  have hT4 : (4 : ℝ) ≤ (N : ℝ) ^ (4 + perronEps N) :=
    hN4.trans (Real.rpow_le_rpow_of_exponent_le hN1R (by linarith))
  have hbound := centeredCoeffPhiHorizontalBound_eventually_le N M hM hMU hL1
    (2 + perronEps N / 2) (by linarith) (by linarith)
    ((N : ℝ) ^ (4 + perronEps N)) hT4
  have hpow := paper_power_bounds_aux N M hN2 hM hMNle hepspos.le hepslt.le
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < Real.log (N : ℝ) := by linarith
  have hden : 0 < (N : ℝ) / Real.log (N : ℝ) := div_pos hn hL
  have hQ0 : 0 ≤ ((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1) :=
    Real.rpow_nonneg (by positivity) _
  calc
    _ ≤ (80 * centeredCoeffPhiTruncationConstant ^ 2 *
          (((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1) /
            Real.sqrt ((N : ℝ) ^ (4 + perronEps N)))) /
          ((N : ℝ) / Real.log (N : ℝ)) :=
      by simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hbound hden.le
    _ ≤ (128 * centeredCoeffPhiTruncationConstant ^ 2 *
          (((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1) /
            Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) +
        128 * centeredCoeffPhiTruncationConstant ^ 2 * 0 *
          Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) /
          ((N : ℝ) / Real.log (N : ℝ)) := by
      apply div_le_div_of_nonneg_right ?_ hden.le
      have hnon : 0 ≤ 128 * centeredCoeffPhiTruncationConstant ^ 2 *
          (((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1) /
            Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) := by positivity
      nlinarith [mul_nonneg hnon (show (0 : ℝ) ≤ 48 by norm_num)]
    _ ≤ _ := by
      simpa only [mul_zero, add_zero, mul_div_assoc] using
        (normalized_paper_bound_aux centeredCoeffPhiTruncationConstant
          (((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1)) 0
          (Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) (Real.log (N : ℝ)) (N : ℝ)
          centeredCoeffPhiTruncationConstant_pos hQ0 hpow.1 hpow.2.1 hpow.2.2
          (by norm_num) hn hL)

theorem centeredCoeffPhi_tildeD31_horizontal_tendsto_zero (M : ℕ) (hM : 2 ≤ M) :
    Tendsto (fun N : ℕ =>
      ‖coefficientHorizontalPair (fun s => tildeD31 N s * centeredCoeffPhi M s)
        (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N))‖ /
        ((N : ℝ) / Real.log (N : ℝ))) atTop (nhds 0) := by
  have hLinf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ =>
      544 * centeredCoeffPhiTruncationConstant ^ 2 * (Real.log (N : ℝ) / (N : ℝ)))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul tendsto_log_natCast_div_self)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℕ),
      hLinf.eventually (eventually_ge_atTop (1 : ℝ))] with N hN hL
    exact div_nonneg (norm_nonneg _) (div_nonneg (Nat.cast_nonneg N) (by linarith))
  · filter_upwards [eventually_gt_atTop M,
      centeredCoeffPhiHorizontalBound_paper_normalized_eventually M hM,
      eventually_gt_atTop (2 : ℕ), eventually_perronEps_pos, eventually_perronEps_lt_one,
      hLinf.eventually (eventually_ge_atTop (1 : ℝ))]
    with N hMN hnorm hN2 hepspos hepslt hL1
    have huniform := centeredCoeffPhi_tildeD31_horizontal_paper N M hM hN2 hepspos hepslt.le
    have hden : 0 < (N : ℝ) / Real.log (N : ℝ) := by
      apply div_pos
      · exact_mod_cast (by omega : 0 < N)
      · linarith
    exact (div_le_div_of_nonneg_right huniform hden.le).trans (hnorm hMN.le)

noncomputable def coefficientPaperHorizontalRemainder (N M : ℕ) : ℂ :=
  coefficientHorizontalPair (fun s => tildeD31 N s * centeredCoeffPhi M s)
    (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N))

noncomputable def coefficientPaperLeftRemainder (N M : ℕ) : ℂ :=
  vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s)
    (-Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) ((N : ℝ) ^ (4 + perronEps N))

theorem centeredCoeffPhi_tildeD31_left_tendsto_zero (M : ℕ) (hM : 2 ≤ M) :
    Tendsto (fun N : ℕ =>
      ‖coefficientPaperLeftRemainder N M‖ / ((N : ℝ) / Real.log (N : ℝ)))
      atTop (nhds 0) := by
  have hLinf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htotal : Tendsto (fun N : ℕ =>
      ‖coefficientPaperHorizontalRemainder N M + coefficientPaperLeftRemainder N M‖ /
        ((N : ℝ) / Real.log (N : ℝ))) atTop (nhds 0) := by
    simpa only [coefficientPaperHorizontalRemainder, coefficientPaperLeftRemainder,
      coefficientHorizontalPair] using
      centeredCoeffPhi_tildeD31_contour_remainder_tendsto_zero M hM
  have hhorizontal : Tendsto (fun N : ℕ =>
      ‖coefficientPaperHorizontalRemainder N M‖ / ((N : ℝ) / Real.log (N : ℝ)))
      atTop (nhds 0) := by
    simpa only [coefficientPaperHorizontalRemainder] using
      centeredCoeffPhi_tildeD31_horizontal_tendsto_zero M hM
  have hsum : Tendsto (fun N : ℕ =>
      (‖coefficientPaperHorizontalRemainder N M + coefficientPaperLeftRemainder N M‖ /
        ((N : ℝ) / Real.log (N : ℝ))) +
      ‖coefficientPaperHorizontalRemainder N M‖ / ((N : ℝ) / Real.log (N : ℝ)))
      atTop (nhds 0) := by simpa only [add_zero] using htotal.add hhorizontal
  apply squeeze_zero' ?_ ?_ (by simpa using hsum)
  · filter_upwards [eventually_gt_atTop (0 : ℕ),
      hLinf.eventually (eventually_ge_atTop (1 : ℝ))] with N hN hL
    exact div_nonneg (norm_nonneg _) (div_nonneg (Nat.cast_nonneg N) (by linarith))
  · filter_upwards [eventually_gt_atTop (0 : ℕ),
      hLinf.eventually (eventually_ge_atTop (1 : ℝ))] with N hN hL
    have hden : 0 < (N : ℝ) / Real.log (N : ℝ) :=
      div_pos (by exact_mod_cast hN) (by linarith)
    calc
      _ = ‖(coefficientPaperHorizontalRemainder N M + coefficientPaperLeftRemainder N M) -
          coefficientPaperHorizontalRemainder N M‖ /
          ((N : ℝ) / Real.log (N : ℝ)) := by
        congr 2
        abel
      _ ≤ (‖coefficientPaperHorizontalRemainder N M + coefficientPaperLeftRemainder N M‖ +
          ‖coefficientPaperHorizontalRemainder N M‖) /
          ((N : ℝ) / Real.log (N : ℝ)) :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) hden.le
      _ = _ := by ring

end
