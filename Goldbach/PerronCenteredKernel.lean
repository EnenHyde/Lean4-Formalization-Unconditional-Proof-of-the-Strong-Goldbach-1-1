import Goldbach.PerronD31
import Goldbach.Chapter20b_TypeITargets

open Complex MeasureTheory intervalIntegral Filter Set
open scoped Real NNReal ENNReal Topology Interval BigOperators

noncomputable section

lemma centeredPerronNum_eq_Icc (N : ℕ) (s : ℂ) :
    centeredPerronNum N s =
      ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N k : ℂ) *
          (perronNum (((N : ℝ) + (k : ℝ)) + 1 / 2) s
            - perronNum (((N : ℝ) + (k : ℝ)) - 1 / 2) s) := by
  unfold centeredPerronNum
  refine Finset.sum_bij
    (s := (Finset.range (2 * N + 1)).filter (fun k => 2 ≤ k))
    (t := Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ))
    (f := fun k => kappaComplex N ((k : ℤ) - (N : ℤ)) *
      (perronNum ((k : ℝ) + 1 / 2) s - perronNum ((k : ℝ) - 1 / 2) s))
    (g := fun b => (kappa N b : ℂ) *
      (perronNum (((N : ℝ) + (b : ℝ)) + 1 / 2) s
        - perronNum (((N : ℝ) + (b : ℝ)) - 1 / 2) s))
    (fun k _ => (k : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hkrange : k < 2 * N + 1 := Finset.mem_range.mp hk'.1
    have hk2 : 2 ≤ k := hk'.2
    apply Finset.mem_Icc.mpr
    constructor <;> omega
  · intro k₁ hk₁ k₂ hk₂ h
    omega
  · intro b hb
    have hb' := Finset.mem_Icc.mp hb
    have hblo : (2 : ℤ) ≤ b + (N : ℤ) := by omega
    have hbhi : b + (N : ℤ) ≤ 2 * (N : ℤ) := by omega
    have hbnonneg : 0 ≤ b + (N : ℤ) := by omega
    let k : ℕ := (b + (N : ℤ)).toNat
    have hkint : (k : ℤ) = b + (N : ℤ) := by
      simp [k, Int.toNat_of_nonneg hbnonneg]
    have hk2 : 2 ≤ k := by omega
    have hkrange : k < 2 * N + 1 := by omega
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkrange, hk2⟩, ?_⟩
    omega
  · intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hmap : (k : ℤ) - (N : ℤ) = (k : ℤ) - (N : ℤ) := rfl
    have hkr : (k : ℝ) = (N : ℝ) + (((k : ℤ) - (N : ℤ) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [kappaComplex_eq_kappa, hkr]

lemma centeredPerronNum_two (N : ℕ) :
    centeredPerronNum N 2 = 2 * residuePhi N 2 := by
  rw [centeredPerronNum_eq_Icc, residuePhi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hM := phi_base_pos N k hk
  have hp : (0 : ℝ) < ((N : ℝ) + (k : ℝ)) + 1 / 2 := by linarith
  have hm : (0 : ℝ) < ((N : ℝ) + (k : ℝ)) - 1 / 2 := by
    have hM2 : (2 : ℝ) ≤ (N : ℝ) + (k : ℝ) := by
      have hk' := Finset.mem_Icc.mp hk
      have h : (2 : ℤ) ≤ (N : ℤ) + k := by omega
      exact_mod_cast h
    linarith
  rw [perronNum_eq_cpow _ hp, perronNum_eq_cpow _ hm]
  rw [phi_base_cast N k]
  norm_num [Complex.cpow_natCast]
  ring

end
