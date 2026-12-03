import Goldbach.Chapter12i_CrossTerm

open scoped BigOperators
open Complex Classical MeasureTheory
open Filter
open scoped Topology

set_option maxHeartbeats 1600000

noncomputable section

namespace Goldbach.MainTermEst

open Goldbach.CrossTerm Goldbach.MainTerm Goldbach.MainTermSharp

/-- **Main term = `MainSum`** (the `a`-sum becomes a Ramanujan sum; Ch12d's `Cmin_main_a_sum`). -/
theorem mainTerm_eq_MainSum (N : ℕ) : mainTerm N = MainSum N := by
  have hz : (∫ β in (-(paramDelta N 1))..(paramDelta N 1),
        ((moebius 1 : ℂ)/(eulerPhi 1 : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β)))
      = ∫ β in (-(paramDelta N 1))..(paramDelta N 1), v N β * v N β * e (-(N:ℝ)*β) := by
    rw [moebius_one_div_phi_one_sq]
    simp
  have h := Cmin_main_a_sum N
  unfold mainTerm
  rw [hz]
  rw [add_comm]
  exact h

/-- **Difference decomposition between the main term and `N·𝔖(N)`**:
`mainTerm − N·𝔖 = (MainSum − N·CoeffSum) − N·(𝔖 − 𝔖_trunc)`. -/
theorem mainTerm_sub_singularSeries_eq (N : ℕ) :
    mainTerm N - (N : ℂ) * ((singularSeries N : ℝ) : ℂ)
      = (MainSum N - (N : ℂ) * CoeffSum N)
        - (N : ℂ) * (((singularSeries N - singularSeriesTruncated N (Nat.floor (paramP N)) : ℝ)) : ℂ) := by
  rw [mainTerm_eq_MainSum, CoeffSum_eq_singularSeriesTruncated]
  push_cast
  ring


/-- **Complete decomposition of the main-term error**:
`mainTerm − N·𝔖 = (MainSum − N·CoeffSum + (Q/π²)FejerSum) + N·(𝔖_trunc − 𝔖) − (Q/π²)FejerSum`. -/
theorem mainTerm_sub_singularSeries_decomp (N : ℕ) :
    mainTerm N - (N : ℂ) * ((singularSeries N : ℝ) : ℂ)
      = (MainSum N - (N : ℂ) * CoeffSum N
          + ((paramQ N / Real.pi^2 : ℝ) : ℂ) * FejerSum N)
        + (N : ℂ) * (((singularSeriesTruncated N (Nat.floor (paramP N)) - singularSeries N : ℝ)) : ℂ)
        - ((paramQ N / Real.pi^2 : ℝ) : ℂ) * FejerSum N := by
  rw [mainTerm_eq_MainSum, CoeffSum_eq_singularSeriesTruncated]
  push_cast
  ring

end Goldbach.MainTermEst
