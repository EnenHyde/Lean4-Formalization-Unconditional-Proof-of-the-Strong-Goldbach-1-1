import Goldbach.Chapter18_PoleCancellation

open scoped BigOperators
open Complex MeasureTheory

noncomputable section

def mellinWeight (s : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (s - 1)

def segmentMellin (N : ℕ) (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in (1 / (N : ℝ))..(1 : ℝ), mellinWeight s t * f t

def Eprod (N : ℕ) (t : ℝ) : ℂ := E1t N t * L3t N t

def E1mean (N : ℕ) (t : ℝ) : ℂ :=
  1 / ((t : ℂ) * Complex.log (1 / (t : ℂ))) - 1 / ((logN N : ℂ) * (t : ℂ)) +
    (constC3 : ℂ)

def L3mean (N : ℕ) (t : ℝ) : ℂ :=
  (-(M1U (paramP N : ℝ) : ℂ) * Complex.log (1 / (t : ℂ)) + (constC0 : ℂ)) / (t : ℂ)

def E1momentPartial (N J : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (J + 1),
    (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)

def L3momentPartial (N J : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (J + 1),
    (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (L3moment N j : ℂ)

def E1mainPartial (N J : ℕ) (t : ℝ) : ℂ :=
  E1mean N t + E1momentPartial N J t

def L3mainPartial (N J : ℕ) (t : ℝ) : ℂ :=
  L3mean N t + L3momentPartial N J t

def E1tailPartial (N J : ℕ) (t : ℝ) : ℂ :=
  E1t N t - E1mainPartial N J t

def L3tailPartial (N J : ℕ) (t : ℝ) : ℂ :=
  L3t N t - L3mainPartial N J t

def EprodFirstClass (N J : ℕ) (t : ℝ) : ℂ :=
  E1tailPartial N J t * L3t N t + E1mainPartial N J t * L3tailPartial N J t

def EprodSecondClass (N J : ℕ) (t : ℝ) : ℂ :=
  E1momentPartial N J t * L3mean N t + E1mean N t * L3momentPartial N J t

def EprodThirdClass (N J : ℕ) (t : ℝ) : ℂ :=
  E1momentPartial N J t * L3momentPartial N J t

lemma product_error_three_classes
    (e l me ml momE momL tailE tailL : ℂ)
    (he : e = me + momE + tailE) (hl : l = ml + momL + tailL) :
    e * l - me * ml =
      ((e - me - momE) * (ml + momL + tailL) +
        (me + momE) * (l - ml - momL)) +
      (momE * ml + me * momL) + momE * momL := by
  rw [he, hl]
  ring

lemma Eprod_eq_mean_add_three_classes (N J : ℕ) (t : ℝ) :
    Eprod N t - E1mean N t * L3mean N t =
      EprodFirstClass N J t + EprodSecondClass N J t + EprodThirdClass N J t := by
  unfold Eprod EprodFirstClass EprodSecondClass EprodThirdClass
    E1tailPartial L3tailPartial E1mainPartial L3mainPartial
  have he : E1t N t = E1mean N t + E1momentPartial N J t +
      (E1t N t - (E1mean N t + E1momentPartial N J t)) := by ring
  have hl : L3t N t = L3mean N t + L3momentPartial N J t +
      (L3t N t - (L3mean N t + L3momentPartial N J t)) := by ring
  rw [he, hl]
  ring

lemma Eprod_eq_main_add_first (N J : ℕ) (t : ℝ) :
    Eprod N t - E1mainPartial N J t * L3mainPartial N J t =
      EprodFirstClass N J t := by
  unfold Eprod EprodFirstClass E1tailPartial L3tailPartial E1mainPartial L3mainPartial
  ring

lemma EprodSecondClass_eq_cross (N J : ℕ) (t : ℝ) :
    EprodSecondClass N J t =
      E1mainPartial N J t * L3mainPartial N J t -
        E1mean N t * L3mean N t - E1momentPartial N J t * L3momentPartial N J t := by
  unfold EprodSecondClass E1mainPartial L3mainPartial
  ring

lemma EprodThirdClass_eq (N J : ℕ) (t : ℝ) :
    EprodThirdClass N J t =
      Eprod N t - E1mean N t * L3mean N t -
        EprodFirstClass N J t - EprodSecondClass N J t := by
  unfold EprodThirdClass Eprod EprodFirstClass EprodSecondClass
    E1tailPartial L3tailPartial E1mainPartial L3mainPartial
  ring

lemma Eprod_eq_sum_pairs (N : ℕ) (t : ℝ) :
    Eprod N t =
      ∑ p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
        (vaughanLambda3 N p.1 : ℂ) * rhoWeight N p.2 *
          Complex.exp (-(((p.1 + p.2 : ℕ) : ℝ) * t)) := by
  unfold Eprod E1t L3t
  rw [Finset.sum_mul_sum]
  calc
    (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        rhoWeight N n * Complex.exp (-((n : ℝ) * t)) *
          ((vaughanLambda3 N m : ℂ) * Complex.exp (-((m : ℝ) * t)))) =
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (vaughanLambda3 N m : ℂ) * rhoWeight N n *
          Complex.exp (-(((m + n : ℕ) : ℝ) * t))) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro m hm
          apply Finset.sum_congr rfl
          intro n hn
          calc
            rhoWeight N n * Complex.exp (-((n : ℝ) * t)) *
                ((vaughanLambda3 N m : ℂ) * Complex.exp (-((m : ℝ) * t))) =
              (vaughanLambda3 N m : ℂ) * rhoWeight N n *
                (Complex.exp (-((n : ℝ) * t)) * Complex.exp (-((m : ℝ) * t))) := by ring
            _ = (vaughanLambda3 N m : ℂ) * rhoWeight N n *
                Complex.exp (-(((m + n : ℕ) : ℝ) * t)) := by
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
    _ = (∑ p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
        (vaughanLambda3 N p.1 : ℂ) * rhoWeight N p.2 *
          Complex.exp (-(((p.1 + p.2 : ℕ) : ℝ) * t))) := by
          exact (Finset.sum_product' (Finset.Icc 1 N) (Finset.Icc 1 N)
            (fun m n => (vaughanLambda3 N m : ℂ) * rhoWeight N n *
              Complex.exp (-(((m + n : ℕ) : ℝ) * t)))).symm

lemma segmentMellin_Eprod_sub_mean (N J : ℕ) (s : ℂ)
    (hE : IntervalIntegrable (fun t => mellinWeight s t * Eprod N t) volume
      (1 / (N : ℝ)) 1)
    (hM : IntervalIntegrable
      (fun t => mellinWeight s t * (E1mean N t * L3mean N t)) volume
      (1 / (N : ℝ)) 1)
    (h1 : IntervalIntegrable (fun t => mellinWeight s t * EprodFirstClass N J t) volume
      (1 / (N : ℝ)) 1)
    (h2 : IntervalIntegrable (fun t => mellinWeight s t * EprodSecondClass N J t) volume
      (1 / (N : ℝ)) 1)
    (h3 : IntervalIntegrable (fun t => mellinWeight s t * EprodThirdClass N J t) volume
      (1 / (N : ℝ)) 1) :
    segmentMellin N (Eprod N) s -
        segmentMellin N (fun t => E1mean N t * L3mean N t) s =
      segmentMellin N (EprodFirstClass N J) s +
        segmentMellin N (EprodSecondClass N J) s +
        segmentMellin N (EprodThirdClass N J) s := by
  have hcongr : (fun t => mellinWeight s t * (Eprod N t - E1mean N t * L3mean N t)) =
      fun t => mellinWeight s t *
        (EprodFirstClass N J t + EprodSecondClass N J t + EprodThirdClass N J t) := by
    funext t
    rw [Eprod_eq_mean_add_three_classes]
  unfold segmentMellin
  calc
    (∫ t in (1 / (N : ℝ))..(1 : ℝ), mellinWeight s t * Eprod N t) -
        ∫ t in (1 / (N : ℝ))..(1 : ℝ),
          mellinWeight s t * (E1mean N t * L3mean N t) =
      ∫ t in (1 / (N : ℝ))..(1 : ℝ),
        mellinWeight s t * (Eprod N t - E1mean N t * L3mean N t) :=
          by simpa only [mul_sub] using (intervalIntegral.integral_sub hE hM).symm
    _ = ∫ t in (1 / (N : ℝ))..(1 : ℝ), mellinWeight s t *
        (EprodFirstClass N J t + EprodSecondClass N J t + EprodThirdClass N J t) := by
          rw [hcongr]
    _ = (∫ t in (1 / (N : ℝ))..(1 : ℝ),
          mellinWeight s t * EprodFirstClass N J t) +
        (∫ t in (1 / (N : ℝ))..(1 : ℝ),
          mellinWeight s t * EprodSecondClass N J t) +
        (∫ t in (1 / (N : ℝ))..(1 : ℝ),
          mellinWeight s t * EprodThirdClass N J t) := by
          simp_rw [mul_add]
          rw [intervalIntegral.integral_add (h1.add h2) h3,
            intervalIntegral.integral_add h1 h2]

lemma segmentMellin_Eprod_sub_main (N J : ℕ) (s : ℂ)
    (hE : IntervalIntegrable (fun t => mellinWeight s t * Eprod N t) volume
      (1 / (N : ℝ)) 1)
    (hM : IntervalIntegrable
      (fun t => mellinWeight s t * (E1mainPartial N J t * L3mainPartial N J t)) volume
      (1 / (N : ℝ)) 1) :
    segmentMellin N (Eprod N) s -
        segmentMellin N (fun t => E1mainPartial N J t * L3mainPartial N J t) s =
      segmentMellin N (EprodFirstClass N J) s := by
  have hcongr : (fun t => mellinWeight s t *
      (Eprod N t - E1mainPartial N J t * L3mainPartial N J t)) =
      fun t => mellinWeight s t * EprodFirstClass N J t := by
    funext t
    rw [Eprod_eq_main_add_first]
  unfold segmentMellin
  calc
    (∫ t in (1 / (N : ℝ))..(1 : ℝ), mellinWeight s t * Eprod N t) -
        ∫ t in (1 / (N : ℝ))..(1 : ℝ), mellinWeight s t *
          (E1mainPartial N J t * L3mainPartial N J t) =
      ∫ t in (1 / (N : ℝ))..(1 : ℝ), mellinWeight s t *
        (Eprod N t - E1mainPartial N J t * L3mainPartial N J t) :=
          by simpa only [mul_sub] using (intervalIntegral.integral_sub hE hM).symm
    _ = ∫ t in (1 / (N : ℝ))..(1 : ℝ), mellinWeight s t * EprodFirstClass N J t := by
          rw [hcongr]

end
