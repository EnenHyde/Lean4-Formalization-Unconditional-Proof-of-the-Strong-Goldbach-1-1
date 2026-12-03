import Goldbach.Chapter12g_MainTermSharp
import Goldbach.Chapter12l_FejerSum
import Goldbach.Chapter12n_VminMajor
set_option maxHeartbeats 1600000


/-!
# Chapter 12m: gcd decomposition of the Fejér correction sum (alternative decomposition for Corollary 12.6)

The outer `Σ_{g|N} g/φ(g)` of the original `FejerSumR_decompose` only gives `N^{o(1)}`, which is not enough to prove
`FejerSum = o(P)` (`P = e^{L^{1/4}}`). This file follows the original's "classifying according to
g = gcd(q,N)" and expands `c_q(−N) = Σ_{e|(q,N)} e·μ(q/e)`, obtaining

`FejerSumR N = Σ_{e|N,e≤P} (e²/φ(e)²)·Σ_{m≤P/e,(m,e)=1} μ(m)m/φ(m)²`,

where the two factors are controlled respectively by `S_cop_polylog` (Ch12l) and the Mertens-type product
`∏_{p|N}(1+p²/(p−1)²) = (log N)^{O(1)}`.
-/

open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

noncomputable section
namespace Goldbach.MainTermSharp

/-- `q` squarefree and `d ∣ q` ⇒ `d` and `q/d` are coprime. -/
lemma coprime_div_of_squarefree {q d : ℕ} (hsq : Squarefree q) (hdvd : d ∣ q) :
    Nat.Coprime d (q / d) := by
  set m := q / d with hm
  by_contra h
  rw [Nat.Prime.not_coprime_iff_dvd] at h
  obtain ⟨p, hp, hpd, hpm⟩ := h
  have hq' : q = d * m := by
    rw [hm]
    exact (Nat.mul_div_cancel' hdvd).symm
  obtain ⟨d', hd'⟩ := hpd
  obtain ⟨m', hm'⟩ := hpm
  have heq : q = p * p * (d' * m') := by
    rw [hq', hd', hm']
    ring
  exact (Nat.squarefree_iff_prime_squarefree.mp hsq) p hp ⟨d' * m', heq⟩

/-- `q` squarefree and `d ∣ q` ⇒ `q/d` is squarefree. -/
lemma squarefree_div_of_squarefree {q d : ℕ} (hsq : Squarefree q) (hdvd : d ∣ q) :
    Squarefree (q / d) := by
  refine Squarefree.squarefree_of_dvd ?_ hsq
  exact ⟨d, by rw [mul_comm]; exact (Nat.mul_div_cancel' hdvd).symm⟩



/-- **gcd decomposition of the Fejér correction sum** (proved via a product-type bijection). -/
lemma FejerSumR_eq_bsum (N : ℕ) :
    FejerSumR N
      = ∑ p ∈ (((Finset.range (Nat.floor (paramP N) + 1)) ×ˢ (Finset.range (Nat.floor (paramP N) + 1))).filter
          (fun p => 0 < p.1 ∧ p.1 ∣ N ∧ Squarefree p.1 ∧ 0 < p.2
            ∧ Nat.Coprime p.2 p.1 ∧ Squarefree p.2 ∧ p.1 * p.2 ≤ Nat.floor (paramP N))),
          ((p.1:ℝ)^2 / (eulerPhi p.1)^2)
            * ((moebius p.2 : ℝ) * (p.2:ℝ) / (eulerPhi p.2)^2) := by
  set P := Nat.floor (paramP N) with hP
  set Q : Finset ℕ := (Finset.range (P + 1)).filter (fun q => 0 < q ∧ Squarefree q) with hQ
  set E : Finset ℕ := (Finset.range (P + 1)).filter
      (fun e => 0 < e ∧ e ∣ N ∧ Squarefree e) with hE
  set M : ℕ → Finset ℕ := fun e => (Finset.range (P / e + 1)).filter
      (fun m => 0 < m ∧ Nat.Coprime m e ∧ Squarefree m) with hM
  set A : Finset (ℕ × ℕ) :=
      (Q ×ˢ (Finset.range (P + 1)).filter (fun d => 0 < d)).filter
        (fun p => p.2 ∣ p.1 ∧ p.2 ∣ N) with hA
  set B : Finset (ℕ × ℕ) :=
      ((Finset.range (P + 1)) ×ˢ (Finset.range (P + 1))).filter
        (fun p => 0 < p.1 ∧ p.1 ∣ N ∧ Squarefree p.1 ∧ 0 < p.2
          ∧ Nat.Coprime p.2 p.1 ∧ Squarefree p.2 ∧ p.1 * p.2 ≤ P) with hB
  -- step 0: FejerSumR = Σ_{q∈Q} q c_q(N)/φ(q)²
  have h0 : FejerSumR N
      = ∑ q ∈ Q, (q:ℝ) * ramanujanSum q N / (eulerPhi q)^2 := by
    unfold FejerSumR
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mem_range] at hq
    by_cases h0q : 0 < q
    · by_cases hsq : Squarefree q
      · rw [if_pos h0q, if_pos ⟨h0q, hsq⟩]
        have hμ1 : (moebius q)^2 = 1 := (moebius_sq_eq_one_iff_squarefree q).mpr hsq
        have hφ0 : (eulerPhi q : ℝ) ≠ 0 := ne_of_gt (eulerPhi_pos q h0q)
        have hsq2 : (moebius q / eulerPhi q)^2 = 1 / (eulerPhi q)^2 := by
          rw [div_pow, hμ1]
        rw [hsq2]
        field_simp
      · rw [if_pos h0q, if_neg (by tauto)]
        have hμ0 : moebius q = 0 := moebius_eq_zero_of_not_squarefree hsq
        rw [hμ0]
        simp
    · rw [if_neg h0q, if_neg (by tauto)]
  rw [h0]
  -- step 1: expand ramanujanSum → double sum
  have h1 : (∑ q ∈ Q, (q:ℝ) * ramanujanSum q N / (eulerPhi q)^2)
      = ∑ q ∈ Q, ∑ d ∈ (Finset.range (q+1)).filter (fun d => d ∣ q ∧ d ∣ N),
          (q:ℝ) * ((d:ℝ) * moebius (q / d)) / (eulerPhi q)^2 := by
    apply Finset.sum_congr rfl
    intro q _
    unfold ramanujanSum
    rw [show (q:ℝ) * (∑ d ∈ (Finset.range (q+1)).filter (fun d => d ∣ q ∧ d ∣ N),
            (d:ℝ) * moebius (q / d)) / (eulerPhi q)^2
        = ∑ d ∈ (Finset.range (q+1)).filter (fun d => d ∣ q ∧ d ∣ N),
            (q:ℝ) * ((d:ℝ) * moebius (q / d)) / (eulerPhi q)^2 from by
      rw [Finset.mul_sum, Finset.sum_div]]
  rw [h1]
  -- step 2: left = sum over A
  have h2 : (∑ q ∈ Q, ∑ d ∈ (Finset.range (q+1)).filter (fun d => d ∣ q ∧ d ∣ N),
        (q:ℝ) * ((d:ℝ) * moebius (q / d)) / (eulerPhi q)^2)
      = ∑ p ∈ A, (p.1:ℝ) * ((p.2:ℝ) * moebius (p.1 / p.2)) / (eulerPhi p.1)^2 := by
    rw [hA]
    conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro q hq
    rw [hQ, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hqlt, hqpos, hqsq⟩ := hq
    have hqle : q ≤ P := by omega
    -- inner: Σ_{d∈I q} = Σ_{d∈range(P+1).filter(0<d)} if d|q ∧ d|N then F else 0
    have hinner : (∑ d ∈ (Finset.range (q+1)).filter (fun d => d ∣ q ∧ d ∣ N),
          (q:ℝ) * ((d:ℝ) * moebius (q / d)) / (eulerPhi q)^2)
        = ∑ d ∈ (Finset.range (P+1)).filter (fun d => 0 < d),
            (if d ∣ q ∧ d ∣ N then
              (q:ℝ) * ((d:ℝ) * moebius (q / d)) / (eulerPhi q)^2 else 0) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      -- both sides reduce to a sum over range(P+1)
      have hL : (∑ d ∈ Finset.range (q+1),
            (if d ∣ q ∧ d ∣ N then (q:ℝ) * ((d:ℝ) * moebius (q / d)) / (eulerPhi q)^2 else 0))
          = ∑ d ∈ Finset.range (P+1),
            (if d ∣ q ∧ d ∣ N then (q:ℝ) * ((d:ℝ) * moebius (q / d)) / (eulerPhi q)^2 else 0) := by
        refine Finset.sum_subset ?_ ?_
        · intro d hd
          rw [Finset.mem_range] at hd ⊢
          omega
        · intro d hd hdnot
          rw [Finset.mem_range] at hd hdnot
          have hdq : ¬ d ∣ q := by
            intro h
            have := Nat.le_of_dvd hqpos h
            omega
          rw [if_neg (fun h => hdq h.1)]
      rw [hL]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mem_range] at hd
      by_cases hd0 : 0 < d
      · rw [if_pos hd0]
      · rw [if_neg hd0]
        by_cases hcond : d ∣ q ∧ d ∣ N
        · rw [if_pos hcond]
          exfalso
          exact hd0 (Nat.pos_of_dvd_of_pos hcond.1 hqpos)
        · rw [if_neg hcond]
    rw [hinner]
  rw [h2]
  -- step 3: sum over A = sum over B (bijection (q,d) ↦ (d, q/d))
  have h3 : (∑ p ∈ A, (p.1:ℝ) * ((p.2:ℝ) * moebius (p.1 / p.2)) / (eulerPhi p.1)^2)
      = ∑ p ∈ B, ((p.1:ℝ)^2 / (eulerPhi p.1)^2)
          * ((moebius p.2 : ℝ) * (p.2:ℝ) / (eulerPhi p.2)^2) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1 / p.2)) ?_ ?_ ?_ ?_
    · -- mem
      intro p hp
      rw [hA, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hpQ, hpd⟩, hpdvd, hpdvdN⟩ := hp
      rw [hQ, Finset.mem_filter, Finset.mem_range] at hpQ
      obtain ⟨hplt, hppos, hpsq⟩ := hpQ
      rw [Finset.mem_filter] at hpd
      obtain ⟨hpdlt, hdpos⟩ := hpd
      rw [Finset.mem_range] at hpdlt
      have hPle : p.1 ≤ P := by omega
      have hdsq : Squarefree p.2 := Squarefree.squarefree_of_dvd hpdvd hpsq
      have hdpos' : 0 < p.2 := hdpos
      have hmpos : 0 < p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd hppos hpdvd) hdpos'
      rw [hB, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨⟨?_, ?_⟩, ?_, ?_, hdsq, ?_, ?_, ?_, ?_⟩
      · omega
      · have h := Nat.div_le_div_right (c := p.2) hPle
        have h2 : P / p.2 ≤ P := Nat.div_le_self P p.2
        omega
      · exact hdpos'
      · exact hpdvdN
      · exact hmpos
      · exact (coprime_div_of_squarefree hpsq hpdvd).symm
      · exact squarefree_div_of_squarefree hpsq hpdvd
      · rw [Nat.mul_div_cancel' hpdvd]
        omega
    · -- injective
      intro a ha b hb hab
      rw [hA, Finset.mem_filter, Finset.mem_product] at ha hb
      obtain ⟨⟨-, -⟩, ha_dvd, -⟩ := ha
      obtain ⟨⟨-, -⟩, hb_dvd, -⟩ := hb
      simp only [Prod.mk.injEq] at hab
      obtain ⟨h2, hdm⟩ := hab
      have ha' : a.1 = a.2 * (a.1 / a.2) := (Nat.mul_div_cancel' ha_dvd).symm
      have hb' : b.1 = b.2 * (b.1 / b.2) := (Nat.mul_div_cancel' hb_dvd).symm
      have h1 : a.1 = b.1 := by
        calc a.1 = a.2 * (a.1 / a.2) := ha'
          _ = b.2 * (a.1 / a.2) := by rw [h2]
          _ = b.2 * (b.1 / b.2) := by rw [hdm]
          _ = b.1 := hb'.symm
      exact Prod.ext h1 h2
    · -- surjective
      intro b hb
      rw [hB, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hb
      obtain ⟨⟨hb1lt, hb2lt⟩, hb1pos, hb1dvdN, hb1sq, hb2pos, hb2cop, hb2sq, hbmulP⟩ := hb
      refine ⟨(b.1 * b.2, b.1), ?_, ?_⟩
      · rw [hA, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · rw [hQ, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, Nat.mul_pos hb1pos hb2pos,
            (Nat.squarefree_mul hb2cop.symm).mpr ⟨hb1sq, hb2sq⟩⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, hb1pos⟩
          have : b.1 * 1 ≤ b.1 * b.2 := Nat.mul_le_mul_left _ (by omega)
          omega
        · exact ⟨b.2, rfl⟩
        · exact hb1dvdN
      · refine Prod.ext rfl ?_
        change b.1 * b.2 / b.1 = b.2
        rw [Nat.mul_comm b.1 b.2]
        exact Nat.mul_div_cancel b.2 hb1pos
    · -- value
      intro p hp
      show (p.1:ℝ) * ((p.2:ℝ) * moebius (p.1 / p.2)) / (eulerPhi p.1)^2
        = ((p.2:ℝ)^2 / (eulerPhi p.2)^2)
          * ((moebius (p.1 / p.2) : ℝ) * ((p.1 / p.2:ℕ):ℝ) / (eulerPhi (p.1 / p.2))^2)
      rw [hA, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hpQ, hpd⟩, hpdvd, -⟩ := hp
      rw [hQ, Finset.mem_filter, Finset.mem_range] at hpQ
      obtain ⟨-, hppos, hpsq⟩ := hpQ
      set m := p.1 / p.2 with hm
      have hq' : p.1 = p.2 * m := by
        rw [hm]
        exact (Nat.mul_div_cancel' hpdvd).symm
      have hcop : Nat.Coprime p.2 m := by
        rw [hm]
        exact coprime_div_of_squarefree hpsq hpdvd
      have hdpos : 0 < p.2 := Nat.pos_of_dvd_of_pos hpdvd hppos
      have hmpos : 0 < m := by
        rw [hm]
        exact Nat.div_pos (Nat.le_of_dvd hppos hpdvd) hdpos
      have hφ : eulerPhi p.1 = eulerPhi p.2 * eulerPhi m := by
        rw [hq']
        exact eulerPhi_mul p.2 m hcop
      have hφd0 : (eulerPhi p.2 : ℝ) ≠ 0 := ne_of_gt (eulerPhi_pos p.2 hdpos)
      have hφm0 : (eulerPhi m : ℝ) ≠ 0 := ne_of_gt (eulerPhi_pos m hmpos)
      rw [hφ]
      rw [hq']
      push_cast
      field_simp
      -- already closed by field_simp
  rw [h3]



/-- **gcd decomposition of the Fejér correction sum (Corollary 12.6 form)**. -/
lemma FejerSumR_gcd_decomp (N : ℕ) :
    FejerSumR N
      = ∑ e ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter
            (fun e => 0 < e ∧ e ∣ N ∧ Squarefree e),
          ((e:ℝ)^2 / (eulerPhi e)^2)
            * (∑ m ∈ (Finset.range (Nat.floor (paramP N) / e + 1)).filter
                (fun m => 0 < m ∧ Nat.Coprime m e ∧ Squarefree m),
                (moebius m : ℝ) * (m:ℝ) / (eulerPhi m)^2) := by
  rw [FejerSumR_eq_bsum]
  set P := Nat.floor (paramP N) with hP
  conv_lhs => rw [Finset.sum_filter, Finset.sum_product]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.mem_range] at he
  by_cases hec : 0 < e ∧ e ∣ N ∧ Squarefree e
  · rw [if_pos hec]
    rw [Finset.mul_sum]
    rw [Finset.sum_filter]
    -- goal: Σ_{m∈range(P+1)} (if Guard then G else 0)
    --       = Σ_{m∈range(P/e+1)} (if mcond then (e²/φe²)*g else 0)
    have hepos : 0 < e := hec.1
    have hLe : P / e + 1 ≤ P + 1 := by
      have := Nat.div_le_self P e
      omega
    -- simplify the LHS guard: hec makes the e-condition hold
    have hLHS : (∑ m ∈ Finset.range (P+1),
        (if (0 < e ∧ e ∣ N ∧ Squarefree e ∧ 0 < m ∧ Nat.Coprime m e ∧ Squarefree m
              ∧ e * m ≤ P) then
          ((e:ℝ)^2 / (eulerPhi e)^2) * ((moebius m : ℝ) * (m:ℝ) / (eulerPhi m)^2) else 0))
        = ∑ m ∈ Finset.range (P+1),
          (if (0 < m ∧ Nat.Coprime m e ∧ Squarefree m ∧ e * m ≤ P) then
            ((e:ℝ)^2 / (eulerPhi e)^2) * ((moebius m : ℝ) * (m:ℝ) / (eulerPhi m)^2) else 0) := by
      apply Finset.sum_congr rfl
      intro m hm
      by_cases hc : 0 < m ∧ Nat.Coprime m e ∧ Squarefree m
      · by_cases hd : e * m ≤ P
        · rw [if_pos ⟨hec.1, hec.2.1, hec.2.2, hc.1, hc.2.1, hc.2.2, hd⟩, if_pos ⟨hc.1, hc.2.1, hc.2.2, hd⟩]
        · rw [if_neg (by tauto), if_neg (by tauto)]
      · rw [if_neg (by tauto), if_neg (by tauto)]
    rw [hLHS]
    -- extend the right-hand side to range(P+1)
    have hext : (∑ m ∈ Finset.range (P / e + 1),
          (if (0 < m ∧ Nat.Coprime m e ∧ Squarefree m) then
            ((e:ℝ)^2 / (eulerPhi e)^2) * ((moebius m : ℝ) * (m:ℝ) / (eulerPhi m)^2) else 0))
        = ∑ m ∈ Finset.range (P+1),
          (if (0 < m ∧ Nat.Coprime m e ∧ Squarefree m ∧ e * m ≤ P) then
            ((e:ℝ)^2 / (eulerPhi e)^2) * ((moebius m : ℝ) * (m:ℝ) / (eulerPhi m)^2) else 0) := by
      have h1 : (∑ m ∈ Finset.range (P / e + 1),
            (if (0 < m ∧ Nat.Coprime m e ∧ Squarefree m) then
              ((e:ℝ)^2 / (eulerPhi e)^2) * ((moebius m : ℝ) * (m:ℝ) / (eulerPhi m)^2) else 0))
          = ∑ m ∈ Finset.range (P / e + 1),
            (if (0 < m ∧ Nat.Coprime m e ∧ Squarefree m ∧ e * m ≤ P) then
              ((e:ℝ)^2 / (eulerPhi e)^2) * ((moebius m : ℝ) * (m:ℝ) / (eulerPhi m)^2) else 0) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mem_range] at hm
        have hm' : m ≤ P / e := by omega
        have hle : e * m ≤ P := by
          rw [mul_comm e m]
          exact (Nat.le_div_iff_mul_le hepos).mp hm'
        by_cases hc : 0 < m ∧ Nat.Coprime m e ∧ Squarefree m
        · rw [if_pos hc, if_pos ⟨hc.1, hc.2.1, hc.2.2, hle⟩]
        · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩)]
      rw [h1]
      refine Finset.sum_subset ?_ ?_
      · intro m hm
        rw [Finset.mem_range] at hm ⊢
        omega
      · intro m hm hmn
        rw [Finset.mem_range] at hm hmn
        have hgt : P < e * m := by
          by_contra hcon
          push Not at hcon
          have : m ≤ P / e := (Nat.le_div_iff_mul_le hepos).mpr (by rwa [mul_comm])
          omega
        rw [if_neg (fun h => absurd h.2.2.2 (by omega))]
    exact hext.symm
  · rw [if_neg hec]
    -- e does not satisfy the condition: the inner LHS sum is zero
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    by_cases hguard : 0 < e ∧ e ∣ N ∧ Squarefree e ∧ 0 < m ∧ Nat.Coprime m e ∧ Squarefree m
        ∧ e * m ≤ P
    · rw [if_pos hguard]
      exact absurd ⟨hguard.1, hguard.2.1, hguard.2.2.1⟩ hec
    · rw [if_neg hguard]



/-! ## Corollary 12.6 prerequisite: two elementary summatory bounds -/


/-- `Σ_{0<m≤X} 1/m ≤ 1 + log X`. -/
lemma sum_inv_le_one_add_log (X : ℕ) :
    (∑ m ∈ (Finset.range (X+1)).filter (fun m => 0 < m), (1:ℝ)/(m:ℝ))
      ≤ 1 + Real.log (X:ℝ) := by
  have hstep : ∀ n : ℕ, 1 ≤ n →
      (1:ℝ)/((n:ℝ)+1) ≤ Real.log ((n:ℝ)+1) - Real.log (n:ℝ) := by
    intro n hn
    have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
    have hn1pos : (0:ℝ) < (n:ℝ) + 1 := by linarith
    have hx : (0:ℝ) < (n:ℝ)/((n:ℝ)+1) := by positivity
    have h := Real.log_le_sub_one_of_pos hx
    have hrw : Real.log ((n:ℝ)/((n:ℝ)+1)) = Real.log (n:ℝ) - Real.log ((n:ℝ)+1) :=
      Real.log_div hnpos.ne' hn1pos.ne'
    rw [hrw] at h
    have hsub : (n:ℝ)/((n:ℝ)+1) = 1 - 1/((n:ℝ)+1) := by
      field_simp
      ring
    rw [hsub] at h
    linarith
  induction X with
  | zero =>
    have h0 : (Finset.range (0+1)).filter (fun m => 0 < m) = (∅ : Finset ℕ) := by decide
    rw [h0]
    simp
  | succ k ih =>
    have hset : (Finset.range (k+1+1)).filter (fun m => 0 < m)
        = insert (k+1) ((Finset.range (k+1)).filter (fun m => 0 < m)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hm, hpos⟩
        by_cases h : m = k + 1
        · exact Or.inl h
        · exact Or.inr ⟨by omega, hpos⟩
      · rintro (rfl | ⟨hm, hpos⟩)
        · exact ⟨by omega, by omega⟩
        · exact ⟨by omega, hpos⟩
    rw [hset, Finset.sum_insert (by simp)]
    by_cases hk : k = 0
    · subst hk
      have h0 : (Finset.range (0+1)).filter (fun m => 0 < m) = (∅ : Finset ℕ) := by decide
      rw [h0]
      simp
    · have hk1 : 1 ≤ k := by omega
      have ihk := ih
      have hstepk := hstep k hk1
      push_cast
      linarith

/-- `Σ_{0<m≤X} m/φ(m)² ≤ C(1+log X)³`. -/
lemma sum_mul_div_phi_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (∑ m ∈ (Finset.range (X+1)).filter (fun m => 0 < m), (m:ℝ)/(eulerPhi m)^2)
        ≤ C * (1 + Real.log (X:ℝ))^3 := by
  rcases eulerPhi_quotient_log_bound with ⟨C0, hC0, hbound⟩
  refine ⟨1 + C0^2, by positivity, ?_⟩
  intro X hX
  have hX3 : (3:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX
  have hlogX1 : (1:ℝ) ≤ Real.log (X:ℝ) := by
    have hlog3 : (1:ℝ) ≤ Real.log 3 := by
      have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
      rwa [Real.log_exp] at h
    exact le_trans hlog3 (Real.log_le_log (by norm_num) hX3)
  have hlogX0 : (0:ℝ) ≤ Real.log (X:ℝ) := le_trans zero_le_one hlogX1
  have hterm : ∀ m ∈ (Finset.range (X+1)).filter (fun m => 0 < m),
      (m:ℝ)/(eulerPhi m)^2 ≤ (1 + C0^2 * (Real.log (X:ℝ))^2) * (1/(m:ℝ)) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨hmlt, hmpos⟩ := hm
    rcases Nat.eq_or_lt_of_le (show 1 ≤ m from hmpos) with h1 | hgt
    · subst h1
      rw [show ((1:ℕ):ℝ) = 1 from by norm_num, eulerPhi_one]
      norm_num
      have hnn : (0:ℝ) ≤ C0^2 * (Real.log (X:ℝ))^2 := mul_nonneg (by positivity) (by positivity)
      linarith
    · have hm2 : 2 ≤ m := by omega
      have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hmpos
      have hmle : m ≤ X := by omega
      have hle := hbound m hm2
      have hlogm : Real.log (m:ℝ) ≤ Real.log (X:ℝ) :=
        Real.log_le_log (by exact_mod_cast hmpos) (by exact_mod_cast hmle)
      have hlogm0 : (0:ℝ) ≤ Real.log (m:ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ m from hmpos))
      have hC0nn : (0:ℝ) ≤ C0 := le_of_lt hC0
      have hC0ll : (0:ℝ) ≤ C0 * Real.log (m:ℝ) := mul_nonneg hC0nn hlogm0
      have hf : (m:ℝ)/(eulerPhi m)^2 = ((m:ℝ)/eulerPhi m)^2/(m:ℝ) := by
        rw [div_pow]
        field_simp
      rw [hf]
      have hle2 : (m:ℝ)/eulerPhi m ≤ C0 * Real.log (X:ℝ) :=
        le_trans hle (mul_le_mul_of_nonneg_left hlogm hC0nn)
      have h2 : ((m:ℝ)/eulerPhi m)^2 ≤ (C0 * Real.log (X:ℝ))^2 := by
        have hφpos : (0:ℝ) < eulerPhi m := eulerPhi_pos m hmpos
        have h1 : (0:ℝ) ≤ (m:ℝ)/eulerPhi m := div_nonneg (by positivity) hφpos.le
        simpa [pow_two] using mul_self_le_mul_self h1 hle2
      have h3 : (C0 * Real.log (X:ℝ))^2 ≤ (1 + C0^2 * (Real.log (X:ℝ))^2) := by
        have heq : (C0 * Real.log (X:ℝ))^2 = C0^2 * (Real.log (X:ℝ))^2 := by ring
        linarith
      calc ((m:ℝ)/eulerPhi m)^2/(m:ℝ)
          ≤ (1 + C0^2 * (Real.log (X:ℝ))^2)/(m:ℝ) := div_le_div_of_nonneg_right (le_trans h2 h3) hmR.le
        _ = (1 + C0^2 * (Real.log (X:ℝ))^2) * (1/(m:ℝ)) := by ring
  have hsum1 : (∑ m ∈ (Finset.range (X+1)).filter (fun m => 0 < m), (m:ℝ)/(eulerPhi m)^2)
      ≤ (1 + C0^2 * (Real.log (X:ℝ))^2) *
          (∑ m ∈ (Finset.range (X+1)).filter (fun m => 0 < m), (1:ℝ)/(m:ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hsum2 := sum_inv_le_one_add_log X
  have hcoefnn : (0:ℝ) ≤ 1 + C0^2 * (Real.log (X:ℝ))^2 := by positivity
  have hstep2 : (1 + C0^2 * (Real.log (X:ℝ))^2) *
        (∑ m ∈ (Finset.range (X+1)).filter (fun m => 0 < m), (1:ℝ)/(m:ℝ))
      ≤ (1 + C0^2 * (Real.log (X:ℝ))^2) * (1 + Real.log (X:ℝ)) :=
    mul_le_mul_of_nonneg_left hsum2 hcoefnn
  have hfin : (1 + C0^2 * (Real.log (X:ℝ))^2) * (1 + Real.log (X:ℝ))
      ≤ (1 + C0^2) * (1 + Real.log (X:ℝ))^3 := by
    nlinarith [hlogX1, sq_nonneg (Real.log (X:ℝ)), sq_nonneg C0]
  linarith [hstep2, hfin]



/-! ## Sharp error term: elementary bounds -/


/-- Elementary bound for the sharp error term: `Σ_{0<m≤X} μ²(m)m²/φ(m)² ≤ C·X·(1+logX)²`. -/
lemma sum_muSq_mul_sq_div_phi_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (∑ m ∈ (Finset.range (X+1)).filter (fun m => 0 < m),
          (moebius m)^2 * (m:ℝ)^2 / (eulerPhi m)^2)
        ≤ C * (X:ℝ) * (1 + Real.log (X:ℝ))^2 := by
  rcases eulerPhi_quotient_log_bound with ⟨C0, hC0, hbound⟩
  refine ⟨C0^2 + 1, by positivity, ?_⟩
  intro X hX
  have hX3 : (3:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX
  have hlogX1 : (1:ℝ) ≤ Real.log (X:ℝ) := by
    have hlog3 : (1:ℝ) ≤ Real.log 3 := by
      have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
      rwa [Real.log_exp] at h
    exact le_trans hlog3 (Real.log_le_log (by norm_num) hX3)
  have hC0nn : (0:ℝ) ≤ C0 := le_of_lt hC0
  set S : Finset ℕ := (Finset.range (X+1)).filter (fun m => 0 < m) with hS
  have hfac_nonneg : (0:ℝ) ≤ (C0^2 + 1) * (1 + Real.log (X:ℝ))^2 := by positivity
  have hterm : ∀ m ∈ S, (moebius m)^2 * (m:ℝ)^2 / (eulerPhi m)^2
      ≤ (C0^2 + 1) * (1 + Real.log (X:ℝ))^2 := by
    intro m hm
    rw [hS, Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨hmlt, hmpos⟩ := hm
    have hmle : m ≤ X := by omega
    have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hmpos
    have hφpos : (0:ℝ) < eulerPhi m := eulerPhi_pos m hmpos
    rcases Nat.eq_or_lt_of_le (show 1 ≤ m from hmpos) with h1 | hgt
    · subst h1
      rw [show ((1:ℕ):ℝ) = 1 from by norm_num, eulerPhi_one, moebius_one]
      norm_num
      have h2 : (1:ℝ) ≤ (1 + Real.log (X:ℝ))^2 := by
        nlinarith [hlogX1, sq_nonneg (1 + Real.log (X:ℝ))]
      nlinarith [h2, sq_nonneg C0]
    · have hm2 : 2 ≤ m := by omega
      have hle := hbound m hm2
      have hlogm : Real.log (m:ℝ) ≤ Real.log (X:ℝ) :=
        Real.log_le_log (by exact_mod_cast hmpos) (by exact_mod_cast hmle)
      have hle2 : (m:ℝ)/eulerPhi m ≤ C0 * Real.log (X:ℝ) :=
        le_trans hle (mul_le_mul_of_nonneg_left hlogm hC0nn)
      have hmφ1 : (0:ℝ) ≤ (m:ℝ)/eulerPhi m := div_nonneg hmR.le hφpos.le
      have hsq : ((m:ℝ)/eulerPhi m)^2 ≤ (C0*Real.log (X:ℝ))^2 := by
        have := mul_self_le_mul_self hmφ1 hle2
        simpa [pow_two] using this
      have hμ2 : (moebius m)^2 ≤ 1 := by
        have hab := moebius_abs_le_one m
        have h1 : |(moebius m : ℝ)| ≤ 1 := by simpa using hab
        nlinarith [abs_nonneg (moebius m : ℝ), sq_abs (moebius m : ℝ)]
      have h2 : (C0*Real.log (X:ℝ))^2 ≤ (C0^2 + 1)*(1 + Real.log (X:ℝ))^2 := by
        have heq : (C0*Real.log (X:ℝ))^2 = C0^2 * (Real.log (X:ℝ))^2 := by ring
        rw [heq]
        nlinarith [hlogX1, sq_nonneg (Real.log (X:ℝ)), sq_nonneg C0]
      have hkey : (moebius m)^2 * (m:ℝ)^2 / (eulerPhi m)^2
          = (moebius m)^2 * ((m:ℝ)/eulerPhi m)^2 := by
        rw [div_pow]
        ring
      rw [hkey]
      calc (moebius m)^2 * ((m:ℝ)/eulerPhi m)^2
          ≤ 1 * (C0*Real.log (X:ℝ))^2 := mul_le_mul hμ2 hsq (by positivity) (by norm_num)
        _ = (C0*Real.log (X:ℝ))^2 := one_mul _
        _ ≤ (C0^2 + 1)*(1 + Real.log (X:ℝ))^2 := h2
  have hsum1 : (∑ m ∈ S, (moebius m)^2 * (m:ℝ)^2 / (eulerPhi m)^2)
      ≤ (S.card : ℝ) * ((C0^2 + 1) * (1 + Real.log (X:ℝ))^2) := by
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have hcard : (S.card : ℝ) ≤ (X:ℝ) := by
    have hsub : S ⊆ (Finset.range (X+1)).erase 0 := by
      intro m hm
      rw [hS, Finset.mem_filter, Finset.mem_range] at hm
      rw [Finset.mem_erase, Finset.mem_range]
      exact ⟨by omega, hm.1⟩
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos X)), Finset.card_range] at h4
    have : S.card ≤ X := by
      rw [hS]
      exact h4
    exact_mod_cast this
  calc (∑ m ∈ S, (moebius m)^2 * (m:ℝ)^2 / (eulerPhi m)^2)
      ≤ (S.card : ℝ) * ((C0^2 + 1) * (1 + Real.log (X:ℝ))^2) := hsum1
    _ ≤ (X:ℝ) * ((C0^2 + 1) * (1 + Real.log (X:ℝ))^2) :=
        mul_le_mul_of_nonneg_right hcard hfac_nonneg
    _ = (C0^2 + 1) * (X:ℝ) * (1 + Real.log (X:ℝ))^2 := by ring



/-! ## Corollary 12.6: uniform bound for the inner S_cop -/


/-- `eulerPhi m ≥ 1` (`m ≥ 1`). -/
lemma eulerPhi_ge_one (m : ℕ) (hm : 1 ≤ m) : (1:ℝ) ≤ eulerPhi m := by
  have hpos : 0 < Nat.totient m := by
    by_contra h
    push Not at h
    have h0 : Nat.totient m = 0 := Nat.eq_zero_of_le_zero h
    have h1 : (0:ℝ) < eulerPhi m := eulerPhi_pos m hm
    rw [show eulerPhi m = (Nat.totient m : ℝ) from rfl, h0] at h1
    norm_num at h1
  have h2 : (1:ℕ) ≤ Nat.totient m := hpos
  have h3 : (1:ℝ) ≤ (Nat.totient m : ℝ) := by exact_mod_cast h2
  simpa [eulerPhi] using h3

/-- `paramP N ≤ N` (`N ≥ 3`). -/
lemma paramP_le_self (N : ℕ) (hN : 3 ≤ N) : paramP N ≤ (N:ℝ) := by
  have hN3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hlog1 : (1:ℝ) ≤ Real.log (N:ℝ) := by
    have hlog3 : (1:ℝ) ≤ Real.log 3 := by
      have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
      rwa [Real.log_exp] at h
    exact le_trans hlog3 (Real.log_le_log (by norm_num) hN3)
  have hpow : (Real.log (N:ℝ))^(1/4:ℝ) ≤ Real.log (N:ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num : (1/4:ℝ) ≤ 1)
    simpa using this
  have harc : paramP N = Real.exp ((Real.log (N:ℝ))^(1/4:ℝ)) := by
    unfold paramP arcCutoff
    rfl
  rw [harc]
  calc Real.exp ((Real.log (N:ℝ))^(1/4:ℝ)) ≤ Real.exp (Real.log (N:ℝ)) := Real.exp_le_exp.mpr hpow
    _ = (N:ℝ) := Real.exp_log (by positivity)

/-- Uniform bound for the inner `S_cop` (modulus `1 ≤ e ≤ N`, `Y ≤ N`, `N ≥ 3`). -/
lemma S_cop_uniform_bound :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ N : ℕ, 3 ≤ N → ∀ e : ℕ, 0 < e → e ≤ N →
      ∀ Y : ℕ, Y ≤ N →
      |∑ q ∈ (Finset.range (Y+1)).filter (fun q => 0 < q ∧ Nat.Coprime q e),
          (moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2|
        ≤ C * (1 + Real.log (N:ℝ))^K := by
  rcases Goldbach.FejerSum.S_cop_polylog with ⟨C1, K1, hC1, hK1, N₁, hb1⟩
  rcases sum_mul_div_phi_sq_le with ⟨C2, hC2, hb2⟩
  set K := max K1 3 with hKdef
  have hKpos : (0:ℝ) < K := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) (le_max_right _ _)
  refine ⟨C1 + C2 + 3, K, by positivity, hKpos, ?_⟩
  intro N hN
  have hN3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hlogN1 : (1:ℝ) ≤ Real.log (N:ℝ) := by
    have hlog3 : (1:ℝ) ≤ Real.log 3 := by
      have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
      rwa [Real.log_exp] at h
    exact le_trans hlog3 (Real.log_le_log (by norm_num) hN3)
  intro e hepos heN Y hYN
  have hbase : (1:ℝ) ≤ 1 + Real.log (N:ℝ) := by linarith
  have hpow1 : (1:ℝ) ≤ (1 + Real.log (N:ℝ))^K := by
    calc (1:ℝ) = (1:ℝ)^K := by simp
      _ ≤ (1 + Real.log (N:ℝ))^K := Real.rpow_le_rpow (by norm_num) hbase (le_of_lt hKpos)
  have hcoef : (0:ℝ) ≤ (1 + Real.log (N:ℝ))^K := le_trans zero_le_one hpow1
  set SC := (∑ q ∈ (Finset.range (Y+1)).filter (fun q => 0 < q ∧ Nat.Coprime q e),
      (moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2) with hSC
  have hSCabs : |SC| ≤ (∑ m ∈ (Finset.range (Y+1)).filter (fun m => 0 < m),
      (m:ℝ)/(eulerPhi m)^2) := by
    rw [hSC]
    have hstep1 : (∑ q ∈ (Finset.range (Y+1)).filter (fun q => 0 < q ∧ Nat.Coprime q e),
        |(moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2|)
        ≤ (∑ q ∈ (Finset.range (Y+1)).filter (fun q => 0 < q ∧ Nat.Coprime q e),
          (q:ℝ)/(eulerPhi q)^2) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [Finset.mem_filter, Finset.mem_range] at hq
      obtain ⟨-, hqpos, -⟩ := hq
      have hφpos : (0:ℝ) < eulerPhi q := eulerPhi_pos q hqpos
      have hμ : |(moebius q : ℝ)| ≤ 1 := by simpa using moebius_abs_le_one q
      have hqcast : (0:ℝ) < (q:ℝ) := by exact_mod_cast hqpos
      rw [abs_div, abs_mul, abs_of_pos hqcast, abs_pow, abs_of_pos hφpos]
      calc |(moebius q : ℝ)| * (q:ℝ) / (eulerPhi q)^2
          ≤ 1 * (q:ℝ) / (eulerPhi q)^2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hμ hqcast.le
        _ = (q:ℝ)/(eulerPhi q)^2 := by rw [one_mul]
    have hstep2 : (∑ q ∈ (Finset.range (Y+1)).filter (fun q => 0 < q ∧ Nat.Coprime q e),
          (q:ℝ)/(eulerPhi q)^2)
        ≤ (∑ m ∈ (Finset.range (Y+1)).filter (fun m => 0 < m), (m:ℝ)/(eulerPhi m)^2) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro q hq
        rw [Finset.mem_filter] at hq ⊢
        exact ⟨hq.1, hq.2.1⟩
      · intro i hi hnot
        rw [Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨-, hipos⟩ := hi
        have hφpos : (0:ℝ) < eulerPhi i := eulerPhi_pos i hipos
        positivity
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hstep1.trans hstep2)
  by_cases heN1 : N₁ ≤ e
  · have h1 : |SC| ≤ C1 * (Real.log (e:ℝ))^K1 := hb1 e heN1 Y
    have hloge : Real.log (e:ℝ) ≤ Real.log (N:ℝ) :=
      Real.log_le_log (by exact_mod_cast hepos) (by exact_mod_cast heN)
    have hloge0 : (0:ℝ) ≤ Real.log (e:ℝ) := Real.log_nonneg (by exact_mod_cast hepos)
    have h2 : (Real.log (e:ℝ))^K1 ≤ (Real.log (N:ℝ))^K1 :=
      Real.rpow_le_rpow hloge0 hloge (le_of_lt hK1)
    have h3 : (Real.log (N:ℝ))^K1 ≤ (1 + Real.log (N:ℝ))^K := by
      have hb : (Real.log (N:ℝ))^K1 ≤ (1 + Real.log (N:ℝ))^K1 :=
        Real.rpow_le_rpow (le_trans zero_le_one hlogN1) (by linarith) (le_of_lt hK1)
      have hb2' : (1 + Real.log (N:ℝ))^K1 ≤ (1 + Real.log (N:ℝ))^K :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
      exact le_trans hb hb2'
    calc |SC| ≤ C1 * (Real.log (e:ℝ))^K1 := h1
      _ ≤ C1 * (1 + Real.log (N:ℝ))^K := by
          apply mul_le_mul_of_nonneg_left (le_trans h2 h3) (le_of_lt hC1)
      _ ≤ (C1 + C2 + 3) * (1 + Real.log (N:ℝ))^K :=
          mul_le_mul_of_nonneg_right (by linarith [hC1, hC2]) hcoef
  · have heN1' : e < N₁ := by omega
    by_cases hY3 : 3 ≤ Y
    · have h1 : |SC| ≤ (∑ m ∈ (Finset.range (Y+1)).filter (fun m => 0 < m), (m:ℝ)/(eulerPhi m)^2) := hSCabs
      have h2 : (∑ m ∈ (Finset.range (Y+1)).filter (fun m => 0 < m), (m:ℝ)/(eulerPhi m)^2)
          ≤ C2 * (1 + Real.log (Y:ℝ))^3 := hb2 Y hY3
      have hlogY : Real.log (Y:ℝ) ≤ Real.log (N:ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < Y)) (by exact_mod_cast hYN)
      have h3 : (1 + Real.log (Y:ℝ))^3 ≤ (1 + Real.log (N:ℝ))^3 := by
        have h4 : (0:ℝ) ≤ 1 + Real.log (Y:ℝ) := by
          have : (0:ℝ) ≤ Real.log (Y:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
          linarith
        exact pow_le_pow_left₀ h4 (by linarith) 3
      have h4 : (1 + Real.log (N:ℝ))^3 ≤ (1 + Real.log (N:ℝ))^K := by
        rw [← Real.rpow_natCast (1 + Real.log (N:ℝ)) 3]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
      have h3' : C2 * (1 + Real.log (Y:ℝ))^3 ≤ C2 * (1 + Real.log (N:ℝ))^3 :=
        mul_le_mul_of_nonneg_left h3 (le_of_lt hC2)
      have h5 : C2 * (1 + Real.log (N:ℝ))^3 ≤ C2 * (1 + Real.log (N:ℝ))^K :=
        mul_le_mul_of_nonneg_left h4 (le_of_lt hC2)
      have h6 : C2 * (1 + Real.log (N:ℝ))^K ≤ (C1 + C2 + 3) * (1 + Real.log (N:ℝ))^K :=
        mul_le_mul_of_nonneg_right (by linarith [hC1, hC2]) hcoef
      linarith [h1, h2, h3', h5, h6]
    · have hY2 : Y ≤ 2 := by omega
      have hφ2 : eulerPhi 2 = 1 := by
        rw [eulerPhi_prime 2 Nat.prime_two]
        norm_num
      have hsub : (Finset.range (Y+1)).filter (fun m => 0 < m) ⊆ ({1, 2} : Finset ℕ) := by
        intro m hm
        rw [Finset.mem_filter, Finset.mem_range] at hm
        rw [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hle : (∑ m ∈ (Finset.range (Y+1)).filter (fun m => 0 < m), (m:ℝ)/(eulerPhi m)^2)
          ≤ ∑ m ∈ ({1, 2} : Finset ℕ), (m:ℝ)/(eulerPhi m)^2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro i hi hnot
        rw [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · rw [eulerPhi_one]
          norm_num
        · rw [hφ2]
          norm_num
      have hval : (∑ m ∈ ({1, 2} : Finset ℕ), (m:ℝ)/(eulerPhi m)^2) = 3 := by
        rw [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
        rw [eulerPhi_one, hφ2]
        norm_num
      have h3 : |SC| ≤ 3 := by
        refine le_trans hSCabs ?_
        rw [hval] at hle
        exact hle
      calc |SC| ≤ 3 := h3
        _ ≤ (C1 + C2 + 3) * (1 + Real.log (N:ℝ))^K := by
            have h4 : (3:ℝ) ≤ C1 + C2 + 3 := by linarith [hC1, hC2]
            have h5 : (3:ℝ) * 1 ≤ (C1 + C2 + 3) * (1 + Real.log (N:ℝ))^K :=
              mul_le_mul h4 hpow1 (by norm_num) (by linarith [hC1, hC2])
            simpa using h5



/-- Polylog reduction for `FejerSumR`: `|FejerSumR N| ≤ C(1+logN)^K·Σ_{e|N,e≤P}e²/φ(e)²`. -/
lemma FejerSumR_abs_le_polylog :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |FejerSumR N|
        ≤ C * (1 + Real.log (N:ℝ))^K *
          (∑ e ∈ (Finset.range (Nat.floor (paramP N)+1)).filter
              (fun e => 0 < e ∧ e ∣ N ∧ Squarefree e),
            (e:ℝ)^2 / (eulerPhi e)^2) := by
  rcases S_cop_uniform_bound with ⟨C1, K1, hC1, hK1, hbound⟩
  refine ⟨C1, K1, hC1, hK1, max 100 3, ?_⟩
  intro N hN
  have hN3 : 3 ≤ N := le_trans (le_max_right 100 3) hN
  rw [FejerSumR_gcd_decomp N]
  set P := Nat.floor (paramP N) with hP
  set E : Finset ℕ := (Finset.range (P+1)).filter (fun e => 0 < e ∧ e ∣ N ∧ Squarefree e) with hE
  have hPle : (P:ℝ) ≤ (N:ℝ) := by
    have h1 : (P:ℝ) ≤ paramP N := Nat.floor_le (le_of_lt (paramP_pos N))
    exact le_trans h1 (paramP_le_self N hN3)
  have hPN : P ≤ N := by exact_mod_cast hPle
  have htri : |(∑ e ∈ E, ((e:ℝ)^2 / (eulerPhi e)^2)
        * (∑ m ∈ (Finset.range (P / e + 1)).filter
            (fun m => 0 < m ∧ Nat.Coprime m e ∧ Squarefree m),
            (moebius m : ℝ) * (m:ℝ) / (eulerPhi m)^2))|
      ≤ ∑ e ∈ E, ((e:ℝ)^2 / (eulerPhi e)^2) * (C1 * (1 + Real.log (N:ℝ))^K1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro e he
    rw [hE, Finset.mem_filter, Finset.mem_range] at he
    obtain ⟨helt, hepos, hedvd, hesq⟩ := he
    have heP : e ≤ P := by omega
    have heN : e ≤ N := le_trans heP hPN
    have hY : P / e ≤ N := le_trans (Nat.div_le_self P e) hPN
    have hinner : (∑ m ∈ (Finset.range (P / e + 1)).filter
          (fun m => 0 < m ∧ Nat.Coprime m e ∧ Squarefree m),
          (moebius m : ℝ) * (m:ℝ) / (eulerPhi m)^2)
        = (∑ m ∈ (Finset.range (P / e + 1)).filter
          (fun m => 0 < m ∧ Nat.Coprime m e),
          (moebius m : ℝ) * (m:ℝ) / (eulerPhi m)^2) := by
      rw [show (Finset.range (P / e + 1)).filter
            (fun m => 0 < m ∧ Nat.Coprime m e ∧ Squarefree m)
          = ((Finset.range (P / e + 1)).filter
            (fun m => 0 < m ∧ Nat.Coprime m e)).filter (fun m => Squarefree m) from by
            ext m
            simp only [Finset.mem_filter]
            tauto]
      exact Goldbach.FejerSum.S_cop_sqfree_eq e (P / e)
    rw [hinner]
    have hcf : (0:ℝ) ≤ (e:ℝ)^2 / (eulerPhi e)^2 := by positivity
    rw [abs_mul, abs_of_nonneg hcf]
    exact mul_le_mul_of_nonneg_left (hbound N hN3 e hepos heN (P / e) hY) hcf
  have hfac : (∑ e ∈ E, ((e:ℝ)^2 / (eulerPhi e)^2) * (C1 * (1 + Real.log (N:ℝ))^K1))
      = C1 * (1 + Real.log (N:ℝ))^K1 * (∑ e ∈ E, (e:ℝ)^2 / (eulerPhi e)^2) := by
    rw [← Finset.sum_mul]
    ring
  calc |(∑ e ∈ E, ((e:ℝ)^2 / (eulerPhi e)^2)
        * (∑ m ∈ (Finset.range (P / e + 1)).filter
            (fun m => 0 < m ∧ Nat.Coprime m e ∧ Squarefree m),
            (moebius m : ℝ) * (m:ℝ) / (eulerPhi m)^2))|
      ≤ ∑ e ∈ E, ((e:ℝ)^2 / (eulerPhi e)^2) * (C1 * (1 + Real.log (N:ℝ))^K1) := htri
    _ = C1 * (1 + Real.log (N:ℝ))^K1 * (∑ e ∈ E, (e:ℝ)^2 / (eulerPhi e)^2) := hfac



/-! ## Corollary 12.6: the (q,N)=1 part of FejerSumR -/

/-- The `(q,N)=1` part of `FejerSumR` is `O((logN)^{O(1)})`. -/
lemma FejerSumR_coprime_part_le :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter
            (fun q => 0 < q ∧ Nat.Coprime q N),
          ramanujanSum q N * (moebius q / eulerPhi q)^2 * (q:ℝ)|
        ≤ C * (1 + Real.log (N:ℝ))^K := by
  rcases Goldbach.FejerSum.S_cop_polylog with ⟨C1, K1, hC1, hK1, N₁, hb1⟩
  refine ⟨C1, K1, hC1, hK1, max N₁ 3, ?_⟩
  intro N hN
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : 0 < N := by omega
  have hlog1 : (1:ℝ) ≤ Real.log (N:ℝ) := by
    have hN3' : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN3
    have hlog3 : (1:ℝ) ≤ Real.log 3 := by
      have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
      rwa [Real.log_exp] at h
    exact le_trans hlog3 (Real.log_le_log (by norm_num) hN3')
  have hsum : (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter
          (fun q => 0 < q ∧ Nat.Coprime q N),
        ramanujanSum q N * (moebius q / eulerPhi q)^2 * (q:ℝ))
      = (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter
          (fun q => 0 < q ∧ Nat.Coprime q N),
        (moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨-, hqpos, hqcop⟩ := hq
    have hφpos : (0:ℝ) < eulerPhi q := eulerPhi_pos q hqpos
    have hcq : ramanujanSum q N = (moebius q : ℝ) := by
      rw [ramanujanSum_holder q N, show Nat.gcd q N = 1 from hqcop, Nat.div_one]
      field_simp
    rw [hcq]
    by_cases hsq : Squarefree q
    · have hμ1 : (moebius q)^2 = 1 := (moebius_sq_eq_one_iff_squarefree q).mpr hsq
      have hfac : (moebius q / eulerPhi q)^2 = 1 / (eulerPhi q)^2 := by
        rw [div_pow, hμ1]
      rw [hfac]
      field_simp
    · have hμ0 : moebius q = 0 := moebius_eq_zero_of_not_squarefree hsq
      rw [hμ0]
      ring
  rw [hsum]
  have h1 := hb1 N hN1 (Nat.floor (paramP N))
  have hle : (Real.log (N:ℝ))^K1 ≤ (1 + Real.log (N:ℝ))^K1 := by
    exact Real.rpow_le_rpow (le_trans zero_le_one hlog1) (by linarith) (le_of_lt hK1)
  calc |∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter
            (fun q => 0 < q ∧ Nat.Coprime q N),
          (moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2|
      ≤ C1 * (Real.log (N:ℝ))^K1 := h1
    _ ≤ C1 * (1 + Real.log (N:ℝ))^K1 :=
        mul_le_mul_of_nonneg_left hle (le_of_lt hC1)



/-! ## Corollary 12.6: elementary bounds needed for the outer-sum estimate -/


/-- `Σ_{n≤X}(n/φ(n))² ≤ C·X·(1+logX)²`. -/
lemma sum_self_div_phi_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (∑ n ∈ (Finset.range (X+1)).filter (fun n => 0 < n),
          ((n:ℝ)/(eulerPhi n))^2) ≤ C * (X:ℝ) * (1 + Real.log (X:ℝ))^2 := by
  rcases eulerPhi_quotient_log_bound with ⟨C0, hC0, hbound⟩
  refine ⟨4 * (C0^2 + 1), by positivity, ?_⟩
  intro X hX
  have hX3 : (3:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX
  have hlogX1 : (1:ℝ) ≤ Real.log (X:ℝ) := by
    have hlog3 : (1:ℝ) ≤ Real.log 3 := by
      have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
      rwa [Real.log_exp] at h
    exact le_trans hlog3 (Real.log_le_log (by norm_num) hX3)
  have hterm : ∀ n ∈ (Finset.range (X+1)).filter (fun n => 0 < n),
      ((n:ℝ)/(eulerPhi n))^2 ≤ (C0^2 + 1) * (1 + Real.log (X:ℝ))^2 := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnlt, hnpos⟩ := hn
    have hnle : n ≤ X := by omega
    rcases Nat.eq_or_lt_of_le (show 1 ≤ n from hnpos) with h1 | hgt
    · subst h1
      rw [show ((1:ℕ):ℝ) = 1 from by norm_num, eulerPhi_one]
      norm_num
      have h2 : (1:ℝ) ≤ (1 + Real.log (X:ℝ))^2 := by
        nlinarith [hlogX1, sq_nonneg (1 + Real.log (X:ℝ))]
      nlinarith [h2, sq_nonneg C0]
    · have hn2 : 2 ≤ n := by omega
      have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hnpos
      have hφpos : (0:ℝ) < eulerPhi n := eulerPhi_pos n hnpos
      have hle := hbound n hn2
      have hlogm : Real.log (n:ℝ) ≤ Real.log (X:ℝ) :=
        Real.log_le_log (by exact_mod_cast hnpos) (by exact_mod_cast hnle)
      have hnn : (0:ℝ) ≤ (n:ℝ)/eulerPhi n := div_nonneg hnR.le hφpos.le
      have hle2 : (n:ℝ)/eulerPhi n ≤ C0 * Real.log (X:ℝ) :=
        le_trans hle (mul_le_mul_of_nonneg_left hlogm (le_of_lt hC0))
      have hsq : ((n:ℝ)/eulerPhi n)^2 ≤ (C0*Real.log (X:ℝ))^2 := by
        have := mul_self_le_mul_self hnn hle2
        simpa [pow_two] using this
      have hfin : (C0*Real.log (X:ℝ))^2 ≤ (C0^2 + 1)*(1 + Real.log (X:ℝ))^2 := by
        have heq : (C0*Real.log (X:ℝ))^2 = C0^2 * (Real.log (X:ℝ))^2 := by ring
        rw [heq]
        nlinarith [hlogX1, sq_nonneg (Real.log (X:ℝ)), sq_nonneg C0]
      exact le_trans hsq hfin
  have hsum : (∑ n ∈ (Finset.range (X+1)).filter (fun n => 0 < n),
        ((n:ℝ)/(eulerPhi n))^2)
      ≤ ((Finset.range (X+1)).filter (fun n => 0 < n)).card *
          ((C0^2 + 1) * (1 + Real.log (X:ℝ))^2) := by
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have hcard : (((Finset.range (X+1)).filter (fun n => 0 < n)).card : ℝ) ≤ (X:ℝ) + 1 := by
    have h1 : ((Finset.range (X+1)).filter (fun n => 0 < n)).card ≤ X + 1 := by
      have := Finset.card_le_card (Finset.filter_subset (fun n => 0 < n) (Finset.range (X+1)))
      simpa using this
    exact_mod_cast h1
  have hcoef : (0:ℝ) ≤ (C0^2 + 1) * (1 + Real.log (X:ℝ))^2 := by positivity
  have hstep : (((Finset.range (X+1)).filter (fun n => 0 < n)).card : ℝ)
        * ((C0^2 + 1) * (1 + Real.log (X:ℝ))^2)
      ≤ ((X:ℝ) + 1) * ((C0^2 + 1) * (1 + Real.log (X:ℝ))^2) :=
    mul_le_mul_of_nonneg_right hcard hcoef
  have hfinal : ((X:ℝ) + 1) * ((C0^2 + 1) * (1 + Real.log (X:ℝ))^2)
      ≤ (4 * (C0^2 + 1)) * (X:ℝ) * (1 + Real.log (X:ℝ))^2 := by
    have hX1 : (1:ℝ) ≤ (X:ℝ) := by linarith
    have hcoef2 : (0:ℝ) ≤ (C0^2 + 1) * (1 + Real.log (X:ℝ))^2 := by positivity
    have h1 : (X:ℝ) + 1 ≤ 4 * (X:ℝ) := by linarith
    calc ((X:ℝ) + 1) * ((C0^2 + 1) * (1 + Real.log (X:ℝ))^2)
        ≤ (4 * (X:ℝ)) * ((C0^2 + 1) * (1 + Real.log (X:ℝ))^2) :=
          mul_le_mul_of_nonneg_right h1 hcoef2
      _ = (4 * (C0^2 + 1)) * (X:ℝ) * (1 + Real.log (X:ℝ))^2 := by ring
  linarith [hsum, hstep, hfinal]



/-! ## Corollary 12.6: reducing FejerSumR to counting squarefree divisors -/

open Goldbach.FejerSum

/-- `e/φ(e) ≤ B(e)`. -/
lemma div_phi_le_B (e : ℕ) (he : 0 < e) : (e:ℝ)/eulerPhi e ≤ B e := by
  have hfilter : (Finset.range (e + 1)).filter (fun p => Nat.Prime p ∧ p ∣ e) = e.primeFactors := by
    ext p
    rw [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hplt, hpp, hpdvd⟩
      exact ⟨hpp, hpdvd, by omega⟩
    · rintro ⟨hpp, hpdvd, -⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd he hpdvd), hpp, hpdvd⟩
  rw [self_div_eulerPhi_eq_prod e he, hfilter]
  unfold B
  apply Finset.prod_le_prod
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hpp.two_le
    exact div_nonneg (by linarith) (by linarith)
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hpp.two_le
    have hp0 : (0:ℝ) < (p:ℝ) := by linarith
    have h1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
    rw [div_le_iff₀ h1]
    have hkey : (1 + 2/(p:ℝ)) * ((p:ℝ) - 1) = (p:ℝ) + 1 - 2/(p:ℝ) := by
      field_simp
      ring
    rw [hkey]
    have h2 : (2:ℝ)/(p:ℝ) ≤ 1 := by
      rw [div_le_one hp0]
      linarith
    nlinarith

/-- `(e/φ(e))² ≤ B(e)²`. -/
lemma sq_div_phi_sq_le_B_sq (e : ℕ) (he : 0 < e) :
    (e:ℝ)^2/(eulerPhi e)^2 ≤ (B e)^2 := by
  have h := div_phi_le_B e he
  have hnn : (0:ℝ) ≤ (e:ℝ)/eulerPhi e := div_nonneg (by positivity) (eulerPhi_pos e he).le
  have hsq : ((e:ℝ)/eulerPhi e)^2 ≤ (B e)^2 := by
    have h2 := mul_self_le_mul_self hnn h
    simpa [pow_two] using h2
  have heq : ((e:ℝ)/eulerPhi e)^2 = (e:ℝ)^2/(eulerPhi e)^2 := by rw [div_pow]
  rwa [heq] at hsq

/-- `B(e) ≤ B(N)` (`e|N`,`e>0`,`N≠0`). -/
lemma B_le_B_of_dvd {e N : ℕ} (he : 0 < e) (hdvd : e ∣ N) (hN : N ≠ 0) : B e ≤ B N := by
  unfold B
  have hsub : e.primeFactors ⊆ N.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    obtain ⟨hpp, hpdvd, -⟩ := hp
    exact ⟨hpp, dvd_trans hpdvd hdvd, hN⟩
  refine Finset.prod_le_prod_of_subset_of_one_le hsub ?_ ?_
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hpp.two_le
    have hp0 : (0:ℝ) < (p:ℝ) := by linarith
    have : (0:ℝ) ≤ 2/(p:ℝ) := by positivity
    linarith
  · intro p hp hnot
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hpp.two_le
    have hp0 : (0:ℝ) < (p:ℝ) := by linarith
    have h2 : (0:ℝ) ≤ 2/(p:ℝ) := by positivity
    linarith

/-- **FejerSumR reduced to counting squarefree divisors**. -/
lemma FejerSumR_abs_le_count :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |FejerSumR N| ≤ C * (1 + Real.log (N:ℝ))^K *
        (((Finset.range (Nat.floor (paramP N)+1)).filter
            (fun e => 0 < e ∧ e ∣ N ∧ Squarefree e)).card : ℝ) := by
  rcases FejerSumR_abs_le_polylog with ⟨C1, K1, hC1, hK1, N1, hb1⟩
  rcases B_le_rpow_log with ⟨K2, hK2, N2, hb2⟩
  refine ⟨C1, K1 + 2*K2, hC1, by positivity, max N1 (max N2 100), ?_⟩
  intro N hN
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN100 : 100 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0:Nat) < N := by omega
  have hlog1 : (1:ℝ) ≤ Real.log (N:ℝ) := by
    have hN3' : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    have hlog3 : (1:ℝ) ≤ Real.log 3 := by
      have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
      rwa [Real.log_exp] at h
    exact le_trans hlog3 (Real.log_le_log (by norm_num) hN3')
  have hlog0 : (0:ℝ) ≤ Real.log (N:ℝ) := le_trans zero_le_one hlog1
  have hbase : (0:ℝ) < 1 + Real.log (N:ℝ) := by linarith
  have hterm : ∀ e ∈ (Finset.range (Nat.floor (paramP N)+1)).filter
        (fun e => 0 < e ∧ e ∣ N ∧ Squarefree e),
      (e:ℝ)^2/(eulerPhi e)^2 ≤ (1 + Real.log (N:ℝ))^(2*K2) := by
    intro e he
    rw [Finset.mem_filter, Finset.mem_range] at he
    obtain ⟨-, hepos, hedvd, hesq⟩ := he
    have h1 : (e:ℝ)^2/(eulerPhi e)^2 ≤ (B e)^2 := sq_div_phi_sq_le_B_sq e hepos
    have h2 : B e ≤ B N := B_le_B_of_dvd hepos hedvd hNpos.ne'
    have h3 : B e ≤ (Real.log (N:ℝ))^K2 := le_trans h2 (hb2 N hN2)
    have hBn : (0:ℝ) ≤ B e := B_nonneg e
    have h4 : (B e)^2 ≤ ((Real.log (N:ℝ))^K2)^2 := pow_le_pow_left₀ hBn h3 2
    have h5 : ((Real.log (N:ℝ))^K2)^2 = (Real.log (N:ℝ))^(2*K2) := by
      rw [← Real.rpow_natCast ((Real.log (N:ℝ))^K2) 2, ← Real.rpow_mul hlog0]
      congr 1
      push_cast
      ring
    have h6 : (Real.log (N:ℝ))^(2*K2) ≤ (1 + Real.log (N:ℝ))^(2*K2) := by
      apply Real.rpow_le_rpow hlog0 (by linarith)
      have : (0:ℝ) < 2*K2 := by positivity
      linarith
    exact le_trans h1 (le_trans h4 (le_trans (le_of_eq h5) h6))
  have hsum : (∑ e ∈ (Finset.range (Nat.floor (paramP N)+1)).filter
        (fun e => 0 < e ∧ e ∣ N ∧ Squarefree e), (e:ℝ)^2/(eulerPhi e)^2)
      ≤ (((Finset.range (Nat.floor (paramP N)+1)).filter
            (fun e => 0 < e ∧ e ∣ N ∧ Squarefree e)).card : ℝ)
          * (1 + Real.log (N:ℝ))^(2*K2) := by
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have hE := hb1 N hN1
  have hstep : |FejerSumR N|
      ≤ C1 * (1 + Real.log (N:ℝ))^K1 *
          ((((Finset.range (Nat.floor (paramP N)+1)).filter
            (fun e => 0 < e ∧ e ∣ N ∧ Squarefree e)).card : ℝ)
            * (1 + Real.log (N:ℝ))^(2*K2)) := by
    refine le_trans hE ?_
    apply mul_le_mul_of_nonneg_left hsum (by positivity)
  have hcomb : C1 * (1 + Real.log (N:ℝ))^K1 *
          ((((Finset.range (Nat.floor (paramP N)+1)).filter
            (fun e => 0 < e ∧ e ∣ N ∧ Squarefree e)).card : ℝ)
            * (1 + Real.log (N:ℝ))^(2*K2))
      = C1 * (1 + Real.log (N:ℝ))^(K1 + 2*K2) *
          (((Finset.range (Nat.floor (paramP N)+1)).filter
            (fun e => 0 < e ∧ e ∣ N ∧ Squarefree e)).card : ℝ) := by
    rw [Real.rpow_add hbase]
    ring
  rw [hcomb] at hstep
  exact hstep



/-! ## Corollary 12.6: counting infrastructure (harmonic bound) -/


/-- Harmonic bound: `Σ_{0<k≤X} 1/k ≤ 1 + log X` (used later for double counting in the `τ` sum). -/
lemma sum_inv_range_le_log (X : ℕ) (hX : 1 ≤ X) :
    (∑ k ∈ (Finset.range (X+1)).filter (fun k => 0 < k), (1:ℝ)/(k:ℝ))
      ≤ 1 + Real.log (X:ℝ) := by
  have hset : (Finset.range (X+1)).filter (fun k => 0 < k) = Finset.Icc 1 X := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hset]
  have h1 : (∑ i ∈ Finset.Icc 1 X, (1:ℝ)/(i:ℝ)) = (harmonic X : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp [one_div]
  rw [h1]
  exact harmonic_le_one_add_log X



/-! ## Corollary 12.6: counting infrastructure (`τ` sum) -/

/-- `Σ_{n≤X} τ(n) ≤ X(1+logX)+1`: double counting. -/
lemma sum_tau_le (X : ℕ) (hX : 1 ≤ X) :
    (∑ n ∈ (Finset.range (X+1)).filter (fun n => 0 < n),
        ((n.divisors).card : ℝ))
      ≤ (X:ℝ) * (1 + Real.log (X:ℝ)) + 1 := by
  set D : Finset ℕ := (Finset.range (X+1)).filter (fun n => 0 < n) with hD
  have hmemD : ∀ n, n ∈ D ↔ n ≤ X ∧ 0 < n := by
    intro n
    rw [hD, Finset.mem_filter, Finset.mem_range]
    omega
  have htau : ∀ n ∈ D, ((n.divisors).card : ℝ)
      = ∑ d ∈ D, (if d ∣ n then (1:ℝ) else 0) := by
    intro n hn
    obtain ⟨hnX, hnpos⟩ := (hmemD n).mp hn
    have hset : D.filter (fun d => d ∣ n) = n.divisors := by
      ext d
      rw [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨hdD, hdvd⟩
        exact ⟨hdvd, hnpos.ne'⟩
      · rintro ⟨hdvd, -⟩
        have hdle : d ≤ n := Nat.le_of_dvd hnpos hdvd
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hnpos
        exact ⟨(hmemD d).mpr ⟨by omega, hdpos⟩, hdvd⟩
    have hc : ((D.filter (fun d => d ∣ n)).card : ℝ)
        = ∑ d ∈ D, (if d ∣ n then (1:ℝ) else 0) := by
      rw [Finset.card_eq_sum_ones]
      push_cast
      rw [Finset.sum_filter]
    rw [← hset]
    exact hc
  have hinner : ∀ d ∈ D,
      (∑ n ∈ D, (if d ∣ n then (1:ℝ) else 0)) = ((X / d : ℕ) : ℝ) := by
    intro d hd
    obtain ⟨hdX, hdpos⟩ := (hmemD d).mp hd
    have hcard : (D.filter (fun n => d ∣ n)).card = X / d := by
      have himg : D.filter (fun n => d ∣ n)
          = ((Finset.range (X / d + 1)).filter (fun k => 0 < k)).image (fun k => k * d) := by
        ext n
        rw [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hnD, hdvd⟩
          obtain ⟨hnX, hnpos⟩ := (hmemD n).mp hnD
          obtain ⟨k, hk⟩ := hdvd
          have hkpos : 0 < k := by
            rcases Nat.eq_zero_or_pos k with hkk | hkk
            · subst hkk
              rw [Nat.mul_zero] at hk
              omega
            · exact hkk
          have hkX : k ≤ X / d := by
            rw [Nat.le_div_iff_mul_le hdpos]
            rw [hk] at hnX
            simpa [Nat.mul_comm] using hnX
          refine ⟨k, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, hkpos⟩
          · rw [hk]
            ring
        · rintro ⟨k, hk, hkn⟩
          rw [Finset.mem_filter, Finset.mem_range] at hk
          obtain ⟨hk1, hkpos⟩ := hk
          have hkd : k * d ≤ X := by
            have h1 : k ≤ X / d := by omega
            exact (Nat.le_div_iff_mul_le hdpos).mp h1
          rw [← hkn]
          exact ⟨(hmemD (k * d)).mpr ⟨hkd, by positivity⟩, ⟨k, by ring⟩⟩
      rw [himg, Finset.card_image_of_injective _
        (fun a b hab => Nat.eq_of_mul_eq_mul_right hdpos hab)]
      have hset2 : (Finset.range (X / d + 1)).filter (fun k => 0 < k)
          = Finset.Icc 1 (X / d) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [hset2, Nat.card_Icc]
      have hge1 : 1 ≤ X / d := by
        rw [Nat.le_div_iff_mul_le hdpos]
        simpa using hdX
      omega
    have hc2 : ((D.filter (fun n => d ∣ n)).card : ℝ)
        = ∑ n ∈ D, (if d ∣ n then (1:ℝ) else 0) := by
      rw [Finset.card_eq_sum_ones]
      push_cast
      rw [Finset.sum_filter]
    rw [← hc2, hcard]
  calc (∑ n ∈ D, ((n.divisors).card : ℝ))
      = ∑ n ∈ D, ∑ d ∈ D, (if d ∣ n then (1:ℝ) else 0) :=
        Finset.sum_congr rfl htau
    _ = ∑ d ∈ D, ∑ n ∈ D, (if d ∣ n then (1:ℝ) else 0) := Finset.sum_comm
    _ = ∑ d ∈ D, ((X / d : ℕ) : ℝ) := Finset.sum_congr rfl hinner
    _ ≤ ∑ d ∈ D, (X:ℝ) / (d:ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        exact Nat.cast_div_le
    _ = (X:ℝ) * (∑ d ∈ D, (1:ℝ) / (d:ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        ring
    _ ≤ (X:ℝ) * (1 + Real.log (X:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := sum_inv_range_le_log X hX
        simpa [hD] using this
    _ ≤ (X:ℝ) * (1 + Real.log (X:ℝ)) + 1 := by linarith



/-! ## Corollary 12.6: Markov-type counting -/

/-- `2^{ω(n)} ≤ τ(n)` (each squarefree divisor corresponds to a divisor). -/
lemma two_pow_card_primeFactors_le_card_divisors {n : ℕ} (hn : 0 < n) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors (by omega)]
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod
  · intro p hp
    norm_num
  · intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpp, hpdvd, hnne⟩ := hp
    have h1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hnne).mp hpdvd
    omega

/-- Markov-type counting: `#{n≤X : ω(n)≥m}·2^m ≤ Στ ≤ X(1+logX)+1`. -/
lemma card_omega_ge_mul_pow_le (X m : ℕ) (hX : 1 ≤ X) :
    (((Finset.range (X+1)).filter (fun n => 0 < n ∧ m ≤ n.primeFactors.card)).card : ℝ)
        * (2:ℝ)^m
      ≤ (X:ℝ) * (1 + Real.log (X:ℝ)) + 1 := by
  set S : Finset ℕ := (Finset.range (X+1)).filter
    (fun n => 0 < n ∧ m ≤ n.primeFactors.card) with hS
  set T : Finset ℕ := (Finset.range (X+1)).filter (fun n => 0 < n) with hT
  have hST : S ⊆ T := by
    intro n hn
    rw [hS, Finset.mem_filter] at hn
    rw [hT, Finset.mem_filter]
    exact ⟨hn.1, hn.2.1⟩
  have hcard : ((S.card : ℝ) * (2:ℝ)^m) = ∑ n ∈ S, (2:ℝ)^m := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcard]
  have h1 : (∑ n ∈ S, (2:ℝ)^m) ≤ ∑ n ∈ S, (2:ℝ)^(n.primeFactors.card) := by
    apply Finset.sum_le_sum
    intro n hn
    rw [hS, Finset.mem_filter] at hn
    exact pow_le_pow_right₀ (by norm_num) hn.2.2
  have h2 : (∑ n ∈ S, (2:ℝ)^(n.primeFactors.card))
      ≤ ∑ n ∈ T, (2:ℝ)^(n.primeFactors.card) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hST
    intro x hxT hxS
    positivity
  have h3 : (∑ n ∈ T, (2:ℝ)^(n.primeFactors.card))
      ≤ ∑ n ∈ T, ((n.divisors).card : ℝ) := by
    apply Finset.sum_le_sum
    intro n hn
    rw [hT, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnX, hnpos⟩ := hn
    have := two_pow_card_primeFactors_le_card_divisors hnpos
    exact_mod_cast this
  have h4 : (∑ n ∈ T, ((n.divisors).card : ℝ))
      ≤ (X:ℝ) * (1 + Real.log (X:ℝ)) + 1 := by
    have := sum_tau_le X hX
    simpa [hT] using this
  linarith [h1, h2, h3, h4]



/-! ## Corollary 12.6: small prime-counting lemma -/

/-- The number of primes up to `X` is `≤ X`. -/
lemma card_primes_le (X : ℕ) :
    ((Finset.range (X+1)).filter Nat.Prime).card ≤ X := by
  have h0 : (0:ℕ) ∈ Finset.range (X+1) := by simp
  have hsub : (Finset.range (X+1)).filter Nat.Prime ⊆ (Finset.range (X+1)).erase 0 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_erase]
    exact ⟨fun h => by subst h; exact hp.2.ne_zero rfl, hp.1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem h0, Finset.card_range] at hcard
  omega



/-! ## Corollary 12.6: counting smooth numbers (squarefree case) -/

lemma omega_ge_of_smooth_sqfree {g Y m : ℕ} (hg : 0 < g) (hsq : Squarefree g)
    (hsm : ∀ p ∈ g.primeFactors, p ≤ Y) (hY : 2 ≤ Y)
    (hm : (m:ℝ) ≤ Real.log ((g:ℝ)/2) / Real.log (Y:ℝ)) :
    m ≤ g.primeFactors.card := by
  have hgR : (0:ℝ) < (g:ℝ) := by exact_mod_cast hg
  have hY2 : (2:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hY
  have hlogY : (0:ℝ) < Real.log (Y:ℝ) := Real.log_pos (by linarith)
  have hprod : (∏ p ∈ g.primeFactors, (p:ℝ)) = (g:ℝ) := by
    have h := Nat.prod_primeFactors_of_squarefree hsq
    rw [← Nat.cast_prod, h]
  have hle_prod : (g:ℝ) ≤ (Y:ℝ)^g.primeFactors.card := by
    rw [← hprod]
    calc (∏ p ∈ g.primeFactors, (p:ℝ))
        ≤ ∏ p ∈ g.primeFactors, (Y:ℝ) := by
          apply Finset.prod_le_prod
          · intro p hp; positivity
          · intro p hp; exact_mod_cast hsm p hp
      _ = (Y:ℝ)^g.primeFactors.card := by rw [Finset.prod_const]
  have hlogg : Real.log (g:ℝ) ≤ (g.primeFactors.card : ℝ) * Real.log (Y:ℝ) := by
    have h1 := Real.log_le_log hgR hle_prod
    rw [Real.log_pow] at h1
    exact h1
  have hlog2 : Real.log ((g:ℝ)/2) ≤ Real.log (g:ℝ) := by
    apply Real.log_le_log
    · linarith
    · linarith
  have hstep : (m:ℝ) ≤ (g.primeFactors.card : ℝ) := by
    have h1 : Real.log ((g:ℝ)/2) / Real.log (Y:ℝ) ≤ (g.primeFactors.card : ℝ) := by
      rw [div_le_iff₀ hlogY]
      nlinarith [hlogg, hlog2]
    linarith
  exact_mod_cast hstep

lemma card_smooth_sqfree_mul_pow_le (X Y m : ℕ) (hX : 1 ≤ X) :
    ((((Finset.range (X+1)).filter (fun g => 0 < g ∧ Squarefree g)).filter
        (fun g => (∀ p ∈ g.primeFactors, p ≤ Y) ∧ m ≤ g.primeFactors.card)).card : ℝ)
        * (2:ℝ)^m
      ≤ (X:ℝ) * (1 + Real.log (X:ℝ)) + 1 := by
  have hsub : ((Finset.range (X+1)).filter (fun g => 0 < g ∧ Squarefree g)).filter
        (fun g => (∀ p ∈ g.primeFactors, p ≤ Y) ∧ m ≤ g.primeFactors.card)
      ⊆ (Finset.range (X+1)).filter (fun n => 0 < n ∧ m ≤ n.primeFactors.card) := by
    intro g hg
    rw [Finset.mem_filter] at hg ⊢
    obtain ⟨hg', hg2⟩ := hg
    rw [Finset.mem_filter] at hg'
    exact ⟨hg'.1, hg'.2.1, hg2.2⟩
  have hcard : ((((Finset.range (X+1)).filter (fun g => 0 < g ∧ Squarefree g)).filter
        (fun g => (∀ p ∈ g.primeFactors, p ≤ Y) ∧ m ≤ g.primeFactors.card)).card : ℝ)
      ≤ (((Finset.range (X+1)).filter (fun n => 0 < n ∧ m ≤ n.primeFactors.card)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2m : (0:ℝ) ≤ (2:ℝ)^m := by positivity
  calc ((((Finset.range (X+1)).filter (fun g => 0 < g ∧ Squarefree g)).filter
        (fun g => (∀ p ∈ g.primeFactors, p ≤ Y) ∧ m ≤ g.primeFactors.card)).card : ℝ)
        * (2:ℝ)^m
      ≤ (((Finset.range (X+1)).filter (fun n => 0 < n ∧ m ≤ n.primeFactors.card)).card : ℝ)
        * (2:ℝ)^m := mul_le_mul_of_nonneg_right hcard h2m
    _ ≤ (X:ℝ) * (1 + Real.log (X:ℝ)) + 1 := card_omega_ge_mul_pow_le X m hX



/-! ## Corollary 12.6: √P instantiation of the lower bound on ω for smooth numbers -/

lemma omega_ge_of_sqrt_lt {g Y m : ℕ} {P L : ℝ}
    (hg : 0 < g) (hsq : Squarefree g) (hsm : ∀ p ∈ g.primeFactors, p ≤ Y)
    (hY : 2 ≤ Y) (hYlog : Real.log (Y:ℝ) ≤ L) (hL : 2 ≤ L)
    (hP4 : 4 ≤ P) (hgP : Real.sqrt P < (g:ℝ))
    (hm : (m:ℝ) * L ≤ Real.log (Real.sqrt P / 2)) :
    m ≤ g.primeFactors.card := by
  have hgR : (0:ℝ) < (g:ℝ) := by exact_mod_cast hg
  have hY2 : (2:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hY
  have hlogY : (0:ℝ) < Real.log (Y:ℝ) := Real.log_pos (by linarith)
  have hLpos : (0:ℝ) < L := by linarith
  have hsqrt2 : (2:ℝ) ≤ Real.sqrt P := by
    have h2 : (2:ℝ) = Real.sqrt 4 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlogpos : (0:ℝ) ≤ Real.log (Real.sqrt P / 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    linarith
  have hg2 : Real.sqrt P / 2 ≤ (g:ℝ)/2 := by linarith
  have hlogle : Real.log (Real.sqrt P / 2) ≤ Real.log ((g:ℝ)/2) := by
    apply Real.log_le_log
    · rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2)]; linarith
    · linarith
  have hm1 : (m:ℝ) ≤ Real.log (Real.sqrt P / 2) / L := by
    rw [le_div_iff₀ hLpos]; linarith
  have hm2 : Real.log (Real.sqrt P / 2) / L ≤ Real.log (Real.sqrt P / 2) / Real.log (Y:ℝ) := by
    apply div_le_div_of_nonneg_left hlogpos hlogY hYlog
  have hm3 : Real.log (Real.sqrt P / 2) / Real.log (Y:ℝ) ≤ Real.log ((g:ℝ)/2) / Real.log (Y:ℝ) := by
    apply div_le_div_of_nonneg_right hlogle hlogY.le
  exact omega_ge_of_smooth_sqfree hg hsq hsm hY (le_trans hm1 (le_trans hm2 hm3))



/-! ## Corollary 12.6: rounding estimate for the threshold m -/

/-- With `m = ⌊log√P / (4L)⌋` we have `m·L ≤ log(√P/2)` (`P ≥ 16`, `L ≥ 2`). -/
lemma floor_sqrt_div_mul_le {P L : ℝ} (hP : 16 ≤ P) (hL : 2 ≤ L) :
    ((Nat.floor (Real.log (Real.sqrt P) / (4 * L)) : ℕ) : ℝ) * L
      ≤ Real.log (Real.sqrt P / 2) := by
  have hPpos : (0:ℝ) < P := by linarith
  have hLpos : (0:ℝ) < L := by linarith
  have hlogP16 : Real.log 16 ≤ Real.log P := Real.log_le_log (by norm_num) hP
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; push_cast; ring
  have hsqrtlog : Real.log (Real.sqrt P) = Real.log P / 2 := Real.log_sqrt (le_of_lt hPpos)
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hbig : 2 * Real.log 2 ≤ Real.log (Real.sqrt P) := by
    rw [hsqrtlog]; linarith
  have hsqrt2 : (2:ℝ) ≤ Real.sqrt P := by
    have h2 : (2:ℝ) = Real.sqrt 4 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt1 : (1:ℝ) ≤ Real.sqrt P := by linarith
  have hlogsqrt_nn : (0:ℝ) ≤ Real.log (Real.sqrt P) := Real.log_nonneg hsqrt1
  have hfl : ((Nat.floor (Real.log (Real.sqrt P) / (4 * L)) : ℕ) : ℝ)
      ≤ Real.log (Real.sqrt P) / (4 * L) := by
    apply Nat.floor_le
    exact div_nonneg hlogsqrt_nn (by linarith)
  have hstep : ((Nat.floor (Real.log (Real.sqrt P) / (4 * L)) : ℕ) : ℝ) * L
      ≤ (Real.log (Real.sqrt P) / (4 * L)) * L :=
    mul_le_mul_of_nonneg_right hfl (by linarith)
  have hsimp : (Real.log (Real.sqrt P) / (4 * L)) * L = Real.log (Real.sqrt P) / 4 := by
    field_simp
  have hlogdiv : Real.log (Real.sqrt P / 2) = Real.log (Real.sqrt P) - Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num)]
  rw [hsimp] at hstep
  rw [hlogdiv]
  linarith [hbig, hstep]



/-! ## Corollary 12.6: substituting the logarithm of paramP -/

/-- `log(paramP N) = (log N)^{1/4}`. -/
lemma log_paramP (N : ℕ) :
    Real.log (paramP N) = (Real.log (N:ℝ))^(1/4:ℝ) := by
  unfold paramP arcCutoff
  rw [Real.log_exp]

/-- `log√(paramP N) = (log N)^{1/4}/2`. -/
lemma log_sqrt_paramP (N : ℕ) :
    Real.log (Real.sqrt (paramP N)) = (Real.log (N:ℝ))^(1/4:ℝ) / 2 := by
  rw [Real.log_sqrt (le_of_lt (paramP_pos N)), log_paramP]



/-! ## Corollary 12.6: lower bound for the exponent of a power of 2 -/

/-- `2^{⌊x⌋} ≥ exp((x-1)·log2)` (`x ≥ 1`). -/
lemma two_pow_floor_ge_exp {x : ℝ} (hx : 1 ≤ x) :
    (2:ℝ)^(Nat.floor x) ≥ Real.exp ((x - 1) * Real.log 2) := by
  have hfloor : (x - 1) ≤ (Nat.floor x : ℝ) := by
    have h1 := Nat.floor_le (by linarith : (0:ℝ) ≤ x)
    have h2 := Nat.lt_floor_add_one x
    linarith
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hmono : Real.exp ((x - 1) * Real.log 2)
      ≤ Real.exp ((Nat.floor x : ℝ) * Real.log 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hfloor hlog2.le)
  have hrpow : (2:ℝ)^(Nat.floor x) = Real.exp ((Nat.floor x : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast (2:ℝ) (Nat.floor x)]
    rw [Real.rpow_def_of_pos (x := 2) (y := ((Nat.floor x : ℕ) : ℝ)) (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  rw [hrpow]
  exact hmono



/-! ## Corollary 12.6: bridging the √P threshold and natural-number sqrt -/

/-- If `g > ⌊√(paramP N)⌋` (natural numbers), then `√(paramP N) < g` (real numbers). -/
lemma sqrt_paramP_lt_of_sqrt_floor_lt {N g : ℕ}
    (h : Nat.sqrt (Nat.floor (paramP N)) < g) :
    Real.sqrt (paramP N) < (g:ℝ) := by
  have h1 : Nat.sqrt (Nat.floor (paramP N)) + 1 ≤ g := by omega
  have h3 : Nat.floor (paramP N) < g * g := by
    have hp : (Nat.sqrt (Nat.floor (paramP N)) + 1) * (Nat.sqrt (Nat.floor (paramP N)) + 1)
        ≤ g * g := Nat.mul_le_mul h1 h1
    exact lt_of_lt_of_le (Nat.lt_succ_sqrt _) hp
  have h4 : paramP N < (g:ℝ)^2 := by
    have h5 : paramP N < (Nat.floor (paramP N) : ℝ) + 1 := Nat.lt_floor_add_one (paramP N)
    have h6 : (Nat.floor (paramP N) : ℝ) + 1 ≤ (g:ℝ)^2 := by
      have h7 : Nat.floor (paramP N) + 1 ≤ g * g := by omega
      have h8 : ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) ≤ ((g * g : ℕ) : ℝ) := by exact_mod_cast h7
      push_cast at h8
      nlinarith [h8]
    linarith
  have hgpos : (0:ℝ) < (g:ℝ) := by exact_mod_cast (by omega : 0 < g)
  calc Real.sqrt (paramP N) < Real.sqrt ((g:ℝ)^2) :=
        Real.sqrt_lt_sqrt (le_of_lt (paramP_pos N)) h4
    _ = (g:ℝ) := Real.sqrt_sq hgpos.le



/-! ## Corollary 12.6: instantiation of smooth-part counting -/

open Filter

noncomputable section
namespace Goldbach.MainTermSharp

/-- Smooth-part counting (instantiated): embed the top interval of `E` into the set `ω≥m` and apply Markov counting.
`Y = ⌊log N⌋`,`m = ⌊log√(paramP N)/(4·loglog N)⌋`. -/
lemma card_smooth_subset_mul_pow_le (N : ℕ)
    (hY2 : 2 ≤ Nat.floor (Real.log (N:ℝ)))
    (hYlog : Real.log (Nat.floor (Real.log (N:ℝ))) ≤ Real.log (Real.log (N:ℝ)))
    (hL2 : 2 ≤ Real.log (Real.log (N:ℝ)))
    (hP16 : 16 ≤ paramP N) :
    (((Finset.range (Nat.floor (paramP N) + 1)).filter (fun g => 0 < g ∧ Squarefree g
        ∧ g ∣ N ∧ (∀ p ∈ g.primeFactors, p ≤ Nat.floor (Real.log (N:ℝ)))
        ∧ Nat.sqrt (Nat.floor (paramP N)) < g)).card : ℝ)
      * (2:ℝ) ^ (Nat.floor (Real.log (Real.sqrt (paramP N)) / (4 * Real.log (Real.log (N:ℝ)))))
      ≤ (Nat.floor (paramP N) : ℝ)
          * (1 + Real.log (Nat.floor (paramP N))) + 1 := by
  set Y : ℕ := Nat.floor (Real.log (N:ℝ)) with hYdef
  set L : ℝ := Real.log (Real.log (N:ℝ)) with hLdef
  set P : ℕ := Nat.floor (paramP N) with hPdef
  set m : ℕ := Nat.floor (Real.log (Real.sqrt (paramP N)) / (4 * Real.log (Real.log (N:ℝ))))
    with hmdef
  have hPge : 16 ≤ P := by
    rw [hPdef]
    exact Nat.le_floor (by exact_mod_cast hP16 : ((16:ℕ):ℝ) ≤ paramP N)
  have hP1 : 1 ≤ P := by omega
  have hmL : (m:ℝ) * L ≤ Real.log (Real.sqrt (paramP N) / 2) := by
    simpa [hmdef] using floor_sqrt_div_mul_le (P := paramP N) (L := L) hP16 hL2
  have hsub : (Finset.range (P + 1)).filter (fun g => 0 < g ∧ Squarefree g
        ∧ g ∣ N ∧ (∀ p ∈ g.primeFactors, p ≤ Y) ∧ Nat.sqrt P < g)
      ⊆ ((Finset.range (P + 1)).filter (fun g => 0 < g ∧ Squarefree g)).filter
        (fun g => (∀ p ∈ g.primeFactors, p ≤ Y) ∧ m ≤ g.primeFactors.card) := by
    intro g hg
    rw [Finset.mem_filter] at hg ⊢
    obtain ⟨hg1, hgpos, hgsq, -, hgsm, hgbig⟩ := hg
    refine ⟨?_, hgsm, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨hg1, hgpos, hgsq⟩
    · exact omega_ge_of_sqrt_lt hgpos hgsq hgsm hY2 hYlog hL2
        (by linarith : (4:ℝ) ≤ paramP N)
        (sqrt_paramP_lt_of_sqrt_floor_lt (N := N) (g := g) hgbig) hmL
  have hcard : (((Finset.range (P+1)).filter (fun g => 0 < g ∧ Squarefree g
        ∧ g ∣ N ∧ (∀ p ∈ g.primeFactors, p ≤ Y) ∧ Nat.sqrt P < g)).card : ℝ)
      ≤ ((((Finset.range (P+1)).filter (fun g => 0 < g ∧ Squarefree g)).filter
        (fun g => (∀ p ∈ g.primeFactors, p ≤ Y) ∧ m ≤ g.primeFactors.card)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2m : (0:ℝ) ≤ (2:ℝ)^m := by positivity
  calc (((Finset.range (P+1)).filter (fun g => 0 < g ∧ Squarefree g
        ∧ g ∣ N ∧ (∀ p ∈ g.primeFactors, p ≤ Y) ∧ Nat.sqrt P < g)).card : ℝ)
        * (2:ℝ)^m
      ≤ ((((Finset.range (P+1)).filter (fun g => 0 < g ∧ Squarefree g)).filter
        (fun g => (∀ p ∈ g.primeFactors, p ≤ Y) ∧ m ≤ g.primeFactors.card)).card : ℝ)
        * (2:ℝ)^m := mul_le_mul_of_nonneg_right hcard h2m
    _ ≤ (P:ℝ) * (1 + Real.log (P:ℝ)) + 1 := card_smooth_sqfree_mul_pow_le P Y m hP1



/-! ## Corollary 12.6: logarithmic bound for the number of prime factors -/

/-- The number of prime factors is `≤ log N / log 2`. -/
lemma card_primeFactors_le_log (N : ℕ) (hN : 0 < N) :
    (N.primeFactors.card : ℝ) ≤ 1 + Real.log (N:ℝ) / Real.log 2 := by
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2N : ((2:ℝ)^(N.primeFactors.card)) ≤ (N:ℝ) := by
    have h2e : ((2:ℝ)^(N.primeFactors.card)) = ∏ p ∈ N.primeFactors, (2:ℝ) :=
      (Finset.prod_const (s := N.primeFactors) (b := (2:ℝ))).symm
    rw [h2e]
    have h1 : ∏ p ∈ N.primeFactors, (2:ℝ) ≤ ∏ p ∈ N.primeFactors, ((p:ℕ):ℝ) := by
      apply Finset.prod_le_prod
      · intro p hp; norm_num
      · intro p hp
        have := (Nat.prime_of_mem_primeFactors hp).two_le
        exact_mod_cast this
    have h2 : (∏ p ∈ N.primeFactors, ((p:ℕ):ℝ)) = ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
    have h3 : ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) ≤ (N:ℝ) := by
      have hdvd : (∏ p ∈ N.primeFactors, p) ∣ N := N.prod_primeFactors_dvd
      have hle : (∏ p ∈ N.primeFactors, p) ≤ N := Nat.le_of_dvd hN hdvd
      exact_mod_cast hle
    linarith [h1, le_of_eq h2, h3]
  have hlog : Real.log ((2:ℝ)^(N.primeFactors.card)) ≤ Real.log (N:ℝ) :=
    Real.log_le_log (by positivity) h2N
  rw [Real.log_pow] at hlog
  have hcard : (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (N:ℝ) := by
    simpa using hlog
  have h1 : (N.primeFactors.card : ℝ) ≤ Real.log (N:ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2pos]; linarith
  linarith


/-- Paper Lemma 10.4 device: `Σ_{p|N} log p/p ≪ loglog N` (Mertens' first theorem + splitting at `p=log N`). -/
lemma sum_log_div_p_primeFactors_le :
    ∃ C : ℝ, ∀ N : ℕ, 3 ≤ N →
      (∑ p ∈ N.primeFactors, Real.log (p:ℝ)/(p:ℝ))
        ≤ C + Real.log (Real.log (N:ℝ)) := by
  rcases mertens_first_nat with ⟨C₀, hC₀, N₀, hM⟩
  refine ⟨C₀ + 1 + (max N₀ 3 : ℝ)^2, ?_⟩
  intro N hN
  have hNpos : 0 < N := by omega
  set L : ℝ := Real.log (N:ℝ) with hLdef
  have hL1 : (1:ℝ) < L := by
    have hlog3 : (1:ℝ) < Real.log 3 := by
      rw [← Real.log_exp (1:ℝ)]
      exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    exact lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hLpos : (0:ℝ) < L := by linarith
  set k : ℕ := Nat.floor L with hkdef
  have hk_le_L : (k:ℝ) ≤ L := by
    simpa [hkdef] using Nat.floor_le (le_of_lt hLpos)

  -- split: p ≤ L and p > L
  have hsplit : (∑ p ∈ N.primeFactors, Real.log (p:ℝ)/(p:ℝ))
      = (∑ p ∈ N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L), Real.log (p:ℝ)/(p:ℝ))
        + (∑ p ∈ N.primeFactors.filter (fun p : ℕ => L < (p:ℝ)), Real.log (p:ℝ)/(p:ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := N.primeFactors) (p := fun p : ℕ => (p:ℝ) ≤ L)]
    congr 1
    apply Finset.sum_congr
    · ext p
      simp only [Finset.mem_filter, not_le]
    · intro p hp
      rfl

  -- Part A:p ≤ L
  have hA : (∑ p ∈ N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L), Real.log (p:ℝ)/(p:ℝ))
      ≤ C₀ + Real.log L + (max N₀ 3 : ℝ)^2 := by
    by_cases hkN₀ : N₀ ≤ k
    · -- Mertens' first theorem
      have hsub : N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L) ⊆ (Finset.range (k+1)).filter Nat.Prime := by
        intro p hp
        rw [Finset.mem_filter] at hp ⊢
        obtain ⟨hpmem, hpL⟩ := hp
        rw [Nat.mem_primeFactors] at hpmem
        obtain ⟨hpp, -, -⟩ := hpmem
        refine ⟨?_, hpp⟩
        rw [Finset.mem_range]
        have hpk : p ≤ k := Nat.le_floor hpL
        omega
      have hle1 : (∑ p ∈ N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L), Real.log (p:ℝ)/(p:ℝ))
          ≤ ∑ p ∈ (Finset.range (k+1)).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro x hx hxs
        positivity
      have hMk := hM k hkN₀
      have hMk2 : (∑ p ∈ (Finset.range (k+1)).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ))
          ≤ Real.log (k:ℝ) + C₀ := by
        have h1 := abs_le.mp hMk
        linarith
      have hlogk : Real.log (k:ℝ) ≤ Real.log L := by
        by_cases hk0 : k = 0
        · rw [hk0]
          simp only [Nat.cast_zero, Real.log_zero]
          exact le_of_lt (Real.log_pos hL1)
        · exact Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hk0)) hk_le_L
      have hsq : (0:ℝ) ≤ (max N₀ 3 : ℝ)^2 := sq_nonneg _
      linarith [hle1, hMk2, hlogk, hsq]
    · -- trivial case k < N₀
      have hklt : k < N₀ := by omega
      have hLsmall : L < (N₀ : ℝ) := by
        have hk1 : (k:ℝ) + 1 ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ N₀)
        have hLlt := Nat.lt_floor_add_one L
        linarith
      have hterm : ∀ p ∈ N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L),
          Real.log (p:ℝ)/(p:ℝ) ≤ L / 2 := by
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hpmem, hpL⟩ := hp
        rw [Nat.mem_primeFactors] at hpmem
        obtain ⟨hpp, hpdvd, -⟩ := hpmem
        have hp2 : 2 ≤ p := hpp.two_le
        have hpR : (0:ℝ) < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
        have hlogp : Real.log (p:ℝ) ≤ L := by
          have hple : p ≤ N := Nat.le_of_dvd hNpos hpdvd
          have hpleR : (p:ℝ) ≤ (N:ℝ) := by exact_mod_cast hple
          simpa [hLdef] using (Real.log_le_log hpR hpleR)
        rw [div_le_iff₀ hpR]
        have hp2R : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp2
        nlinarith [hlogp, hp2R, hLpos]
      have hsum2 : (∑ p ∈ N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L), Real.log (p:ℝ)/(p:ℝ))
          ≤ (N₀ : ℝ) * (L / 2) := by
        have hcard : (((N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L)).card : ℕ) : ℝ) ≤ (N₀:ℝ) := by
          have hsubf : N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L) ⊆ Finset.range (k+1) := by
            intro p hp
            rw [Finset.mem_filter] at hp
            obtain ⟨_, hpL⟩ := hp
            have hpk : p ≤ k := Nat.le_floor hpL
            rw [Finset.mem_range]
            omega
          have h1 : (N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L)).card ≤ k + 1 := by
            exact le_trans (Finset.card_le_card hsubf) (by simp)
          have h2 : k + 1 ≤ N₀ := by omega
          exact_mod_cast (le_trans h1 h2)
        have hstep : (∑ p ∈ N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L), Real.log (p:ℝ)/(p:ℝ))
            ≤ ∑ p ∈ N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L), L / 2 :=
          Finset.sum_le_sum hterm
        have hconst : (∑ p ∈ N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L), L / 2)
            = ((N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L)).card : ℝ) * (L / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [hconst] at hstep
        exact le_trans hstep (mul_le_mul_of_nonneg_right hcard (by linarith))
      have hN₀bound : (N₀ : ℝ) * (L / 2) ≤ (max N₀ 3 : ℝ)^2 := by
        have hmax : (N₀:ℝ) ≤ (max N₀ 3 : ℝ) := by
          have : N₀ ≤ max N₀ 3 := le_max_left _ _
          exact_mod_cast this
        have hLle : L ≤ (max N₀ 3 : ℝ) := by linarith [hLsmall, hmax]
        have hmaxpos : (0:ℝ) ≤ (max N₀ 3 : ℝ) := by positivity
        nlinarith [hmax, hLle, hmaxpos]
      have hClogL : (0:ℝ) ≤ C₀ + Real.log L := by
        have hC₀nn : (0:ℝ) ≤ C₀ := le_of_lt hC₀
        have hlogLnn : (0:ℝ) ≤ Real.log L := le_of_lt (Real.log_pos hL1)
        linarith
      linarith [hsum2, hN₀bound, hClogL]

  -- Part B:p > L
  have hB : (∑ p ∈ N.primeFactors.filter (fun p : ℕ => L < (p:ℝ)), Real.log (p:ℝ)/(p:ℝ)) ≤ 1 := by
    have hterm : ∀ p ∈ N.primeFactors.filter (fun p : ℕ => L < (p:ℝ)),
        Real.log (p:ℝ)/(p:ℝ) ≤ Real.log (p:ℝ)/L := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpmem, hpbig⟩ := hp
      rw [Nat.mem_primeFactors] at hpmem
      obtain ⟨hpp, -, -⟩ := hpmem
      have hpR : (0:ℝ) < (p:ℝ) := by exact_mod_cast hpp.pos
      have hp2 : 2 ≤ p := hpp.two_le
      have hp1 : 1 ≤ p := by omega
      have hlogpnn : (0:ℝ) ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp1)
      rw [div_le_div_iff₀ hpR hLpos]
      nlinarith [hlogpnn, hpbig]
    have hstep := Finset.sum_le_sum hterm
    have hfac : (∑ p ∈ N.primeFactors.filter (fun p : ℕ => L < (p:ℝ)), Real.log (p:ℝ)/L)
        = (1/L) * (∑ p ∈ N.primeFactors.filter (fun p : ℕ => L < (p:ℝ)), Real.log (p:ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    have hsub : (∑ p ∈ N.primeFactors.filter (fun p : ℕ => L < (p:ℝ)), Real.log (p:ℝ))
        ≤ ∑ p ∈ N.primeFactors, Real.log (p:ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · exact Finset.filter_subset (fun p : ℕ => L < (p:ℝ)) N.primeFactors
      · intro x hx hxs
        rw [Nat.mem_primeFactors] at hx
        obtain ⟨hpp, -, -⟩ := hx
        have hx2 : 2 ≤ x := hpp.two_le
        have hx1 : 1 ≤ x := by omega
        exact Real.log_nonneg (by exact_mod_cast hx1)
    have hprod_le : (∏ p ∈ N.primeFactors, (p:ℝ)) ≤ (N:ℝ) := by
      have hdvd : (∏ p ∈ N.primeFactors, p) ∣ N := N.prod_primeFactors_dvd
      have hpos : 0 < ∏ p ∈ N.primeFactors, p := by
        apply Finset.prod_pos
        intro p hp
        exact (Nat.prime_of_mem_primeFactors hp).pos
      have hle : (∏ p ∈ N.primeFactors, p) ≤ N := Nat.le_of_dvd hNpos hdvd
      have hcast : ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast hle
      simpa [Nat.cast_prod] using hcast
    have hlogprod : (∑ p ∈ N.primeFactors, Real.log (p:ℝ)) = Real.log (∏ p ∈ N.primeFactors, (p:ℝ)) := by
      rw [Real.log_prod]
      intro x hx
      exact_mod_cast (Nat.prime_of_mem_primeFactors hx).ne_zero
    have hlogle : (∑ p ∈ N.primeFactors, Real.log (p:ℝ)) ≤ L := by
      rw [hlogprod]
      have hprod_pos : (0:ℝ) < ∏ p ∈ N.primeFactors, (p:ℝ) := by
        apply Finset.prod_pos
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      have := Real.log_le_log hprod_pos hprod_le
      simpa [hLdef] using this
    calc (∑ p ∈ N.primeFactors.filter (fun p : ℕ => L < (p:ℝ)), Real.log (p:ℝ)/(p:ℝ))
        ≤ ∑ p ∈ N.primeFactors.filter (fun p : ℕ => L < (p:ℝ)), Real.log (p:ℝ)/L := hstep
      _ = (1/L) * (∑ p ∈ N.primeFactors.filter (fun p : ℕ => L < (p:ℝ)), Real.log (p:ℝ)) := hfac
      _ ≤ (1/L) * (∑ p ∈ N.primeFactors, Real.log (p:ℝ)) := by
          apply mul_le_mul_of_nonneg_left hsub
          positivity
      _ ≤ (1/L) * L := by
          apply mul_le_mul_of_nonneg_left hlogle
          positivity
      _ = 1 := by field_simp

  -- merge
  rw [hsplit]
  have hsq : (0:ℝ) ≤ (max N₀ 3 : ℝ)^2 := sq_nonneg _
  have hlogeq : Real.log L = Real.log (Real.log (N:ℝ)) := by rw [hLdef]
  rw [hlogeq]
  linarith [hA, hB, hsq]

/-- Counting large prime parts: `Σ_{p|N, logN<p} 1/p ≤ 1/loglog N` (the large-prime device for `(q,N)>1` in the paper's Corollary 12.6). -/
lemma sum_inv_primeFactors_gt_le :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ p ∈ N.primeFactors.filter (fun p : ℕ => Real.log (N:ℝ) < (p:ℝ)), (1:ℝ)/(p:ℝ))
        ≤ C / Real.log (Real.log (N:ℝ)) := by
  refine ⟨1, by norm_num, 20, ?_⟩
  intro N hN
  have hNpos : 0 < N := by omega
  set L : ℝ := Real.log (N:ℝ) with hLdef
  set LL : ℝ := Real.log L with hLLdef
  have hL1 : (1:ℝ) < L := by
    have hlog3 : (1:ℝ) < Real.log 3 := by
      rw [← Real.log_exp (1:ℝ)]
      exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    exact lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ N)))
  have hLpos : (0:ℝ) < L := by linarith
  have hLLpos : (0:ℝ) < LL := by rw [hLLdef]; exact Real.log_pos hL1
  set F : Finset ℕ := N.primeFactors.filter (fun p : ℕ => L < (p:ℝ)) with hFdef

  -- Σ_{p∈F} log p ≤ log N = L
  have hlogF_le : (∑ p ∈ F, Real.log (p:ℝ)) ≤ L := by
    have hsub : F ⊆ N.primeFactors := by rw [hFdef]; exact Finset.filter_subset _ _
    have hle : (∑ p ∈ F, Real.log (p:ℝ)) ≤ ∑ p ∈ N.primeFactors, Real.log (p:ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro x hx hxs
      rw [Nat.mem_primeFactors] at hx
      obtain ⟨hpp, -, -⟩ := hx
      have hx2 : 2 ≤ x := hpp.two_le
      have hx1 : 1 ≤ x := by omega
      exact Real.log_nonneg (by exact_mod_cast hx1)
    have hlogprod : (∑ p ∈ N.primeFactors, Real.log (p:ℝ)) = Real.log (∏ p ∈ N.primeFactors, (p:ℝ)) := by
      rw [Real.log_prod]
      intro x hx
      exact_mod_cast (Nat.prime_of_mem_primeFactors hx).ne_zero
    have hprod_le : (∏ p ∈ N.primeFactors, (p:ℝ)) ≤ (N:ℝ) := by
      have hle : (∏ p ∈ N.primeFactors, p) ≤ N := Nat.le_of_dvd hNpos N.prod_primeFactors_dvd
      have hcast : ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast hle
      simpa [Nat.cast_prod] using hcast
    have hprod_pos : (0:ℝ) < ∏ p ∈ N.primeFactors, (p:ℝ) := by
      apply Finset.prod_pos
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hlogN : Real.log (∏ p ∈ N.primeFactors, (p:ℝ)) ≤ L := by
      have := Real.log_le_log hprod_pos hprod_le
      simpa [hLdef] using this
    rw [← hlogprod] at hlogN
    exact le_trans hle hlogN

  -- each large prime p satisfies LL ≤ log p
  have hbig : ∀ p ∈ F, LL ≤ Real.log (p:ℝ) := by
    intro p hp
    rw [hFdef, Finset.mem_filter] at hp
    obtain ⟨_, hpL⟩ := hp
    rw [hLLdef]
    exact Real.log_le_log hLpos (le_of_lt hpL)

  -- #F·LL ≤ Σ_{p∈F} log p
  have hcard_mul : ((F.card : ℝ) * LL) ≤ ∑ p ∈ F, Real.log (p:ℝ) := by
    have hsum : (∑ p ∈ F, LL) ≤ ∑ p ∈ F, Real.log (p:ℝ) := Finset.sum_le_sum hbig
    have hconst : (∑ p ∈ F, LL) = (F.card : ℝ) * LL := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hsum
    exact hsum

  -- #F ≤ L / LL
  have hcard : (F.card : ℝ) ≤ L / LL := by
    rw [le_div_iff₀ hLLpos]
    have hcm := le_trans hcard_mul hlogF_le
    exact hcm

  -- Σ_{p∈F} 1/p ≤ #F / L
  have hsum_inv : (∑ p ∈ F, (1:ℝ)/(p:ℝ)) ≤ (F.card : ℝ) / L := by
    have hterm : ∀ p ∈ F, (1:ℝ)/(p:ℝ) ≤ (1:ℝ)/L := by
      intro p hp
      rw [hFdef, Finset.mem_filter] at hp
      obtain ⟨hpmem, hpL⟩ := hp
      rw [Nat.mem_primeFactors] at hpmem
      obtain ⟨hpp, -, -⟩ := hpmem
      have hpR : (0:ℝ) < (p:ℝ) := by exact_mod_cast hpp.pos
      rw [div_le_div_iff₀ hpR hLpos]
      nlinarith [hpL]
    have hsum : (∑ p ∈ F, (1:ℝ)/(p:ℝ)) ≤ ∑ p ∈ F, (1:ℝ)/L := Finset.sum_le_sum hterm
    have hconst : (∑ p ∈ F, (1:ℝ)/L) = (F.card : ℝ) * ((1:ℝ)/L) := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hsum
    calc (∑ p ∈ F, (1:ℝ)/(p:ℝ))
        ≤ (F.card : ℝ) * ((1:ℝ)/L) := hsum
      _ = (F.card : ℝ) / L := by ring

  -- Σ 1/p ≤ (L/LL)/L = 1/LL
  calc (∑ p ∈ N.primeFactors.filter (fun p : ℕ => Real.log (N:ℝ) < (p:ℝ)), (1:ℝ)/(p:ℝ))
      = ∑ p ∈ F, (1:ℝ)/(p:ℝ) := by rw [hFdef]
    _ ≤ (F.card : ℝ) / L := hsum_inv
    _ ≤ (L / LL) / L := by
        apply div_le_div_of_nonneg_right hcard hLpos.le
    _ = 1 / LL := by field_simp [ne_of_gt hLpos, ne_of_gt hLLpos]
    _ = (1:ℝ) / Real.log (Real.log (N:ℝ)) := by rw [hLLdef, hLdef]

/-- Counting large prime parts (general threshold): `Σ_{p|N, X<p} 1/p ≤ logN/(X·logX)` (X>1). -/
lemma sum_inv_primeFactors_gt_le_gen (N : ℕ) (X : ℝ) (hN : 3 ≤ N) (hX1 : 1 < X) :
    (∑ p ∈ N.primeFactors.filter (fun p : ℕ => X < (p:ℝ)), (1:ℝ)/(p:ℝ))
      ≤ (Real.log (N:ℝ)) / (X * Real.log X) := by
  have hNpos : 0 < N := by omega
  have hXpos : (0:ℝ) < X := lt_trans (by norm_num) hX1
  have hlogXpos : (0:ℝ) < Real.log X := Real.log_pos hX1
  set F : Finset ℕ := N.primeFactors.filter (fun p : ℕ => X < (p:ℝ)) with hFdef

  -- Σ_{p∈F} log p ≤ log N
  have hlogF_le : (∑ p ∈ F, Real.log (p:ℝ)) ≤ Real.log (N:ℝ) := by
    have hsub : F ⊆ N.primeFactors := by rw [hFdef]; exact Finset.filter_subset _ _
    have hle : (∑ p ∈ F, Real.log (p:ℝ)) ≤ ∑ p ∈ N.primeFactors, Real.log (p:ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro x hx hxs
      rw [Nat.mem_primeFactors] at hx
      obtain ⟨hpp, -, -⟩ := hx
      have hx2 : 2 ≤ x := hpp.two_le
      have hx1 : 1 ≤ x := by omega
      exact Real.log_nonneg (by exact_mod_cast hx1)
    have hlogprod : (∑ p ∈ N.primeFactors, Real.log (p:ℝ)) = Real.log (∏ p ∈ N.primeFactors, (p:ℝ)) := by
      rw [Real.log_prod]
      intro x hx
      exact_mod_cast (Nat.prime_of_mem_primeFactors hx).ne_zero
    have hprod_le : (∏ p ∈ N.primeFactors, (p:ℝ)) ≤ (N:ℝ) := by
      have hle : (∏ p ∈ N.primeFactors, p) ≤ N := Nat.le_of_dvd hNpos N.prod_primeFactors_dvd
      have hcast : ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast hle
      simpa [Nat.cast_prod] using hcast
    have hprod_pos : (0:ℝ) < ∏ p ∈ N.primeFactors, (p:ℝ) := by
      apply Finset.prod_pos
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hlogN : Real.log (∏ p ∈ N.primeFactors, (p:ℝ)) ≤ Real.log (N:ℝ) := by
      have := Real.log_le_log hprod_pos hprod_le
      exact this
    rw [← hlogprod] at hlogN
    exact le_trans hle hlogN

  -- each p ∈ F satisfies log X ≤ log p
  have hbig : ∀ p ∈ F, Real.log X ≤ Real.log (p:ℝ) := by
    intro p hp
    rw [hFdef, Finset.mem_filter] at hp
    obtain ⟨_, hpX⟩ := hp
    exact Real.log_le_log hXpos (le_of_lt hpX)

  -- #F·logX ≤ Σ_{p∈F} log p
  have hcard_mul : ((F.card : ℝ) * Real.log X) ≤ ∑ p ∈ F, Real.log (p:ℝ) := by
    have hsum : (∑ p ∈ F, Real.log X) ≤ ∑ p ∈ F, Real.log (p:ℝ) := Finset.sum_le_sum hbig
    have hconst : (∑ p ∈ F, Real.log X) = (F.card : ℝ) * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hsum
    exact hsum

  -- #F ≤ logN / logX
  have hcard : (F.card : ℝ) ≤ Real.log (N:ℝ) / Real.log X := by
    rw [le_div_iff₀ hlogXpos]
    exact le_trans hcard_mul hlogF_le

  -- Σ_{p∈F} 1/p ≤ #F / X
  have hsum_inv : (∑ p ∈ F, (1:ℝ)/(p:ℝ)) ≤ (F.card : ℝ) / X := by
    have hterm : ∀ p ∈ F, (1:ℝ)/(p:ℝ) ≤ (1:ℝ)/X := by
      intro p hp
      rw [hFdef, Finset.mem_filter] at hp
      obtain ⟨hpmem, hpX⟩ := hp
      rw [Nat.mem_primeFactors] at hpmem
      obtain ⟨hpp, -, -⟩ := hpmem
      have hpR : (0:ℝ) < (p:ℝ) := by exact_mod_cast hpp.pos
      rw [div_le_div_iff₀ hpR hXpos]
      nlinarith [hpX]
    have hsum : (∑ p ∈ F, (1:ℝ)/(p:ℝ)) ≤ ∑ p ∈ F, (1:ℝ)/X := Finset.sum_le_sum hterm
    have hconst : (∑ p ∈ F, (1:ℝ)/X) = (F.card : ℝ) * ((1:ℝ)/X) := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hsum
    calc (∑ p ∈ F, (1:ℝ)/(p:ℝ))
        ≤ (F.card : ℝ) * ((1:ℝ)/X) := hsum
      _ = (F.card : ℝ) / X := by ring

  -- final
  calc (∑ p ∈ N.primeFactors.filter (fun p : ℕ => X < (p:ℝ)), (1:ℝ)/(p:ℝ))
      = ∑ p ∈ F, (1:ℝ)/(p:ℝ) := by rw [hFdef]
    _ ≤ (F.card : ℝ) / X := hsum_inv
    _ ≤ (Real.log (N:ℝ) / Real.log X) / X := by
        apply div_le_div_of_nonneg_right hcard hXpos.le
    _ = (Real.log (N:ℝ)) / (X * Real.log X) := by field_simp [ne_of_gt hXpos, ne_of_gt hlogXpos]

/-- Existence of a large prime factor: `g > √P`, `ω(g) < m`, and `X^m ≤ √P` (X>1) ⟹ there exists a prime factor `p > X`. -/
lemma exists_prime_gt_of_sqrt_lt {g m : ℕ} {P X : ℝ}
    (hsq : Squarefree g) (hg : 0 < g)
    (hP : Real.sqrt P < (g:ℝ)) (hcard : g.primeFactors.card < m)
    (hXm : X^m ≤ Real.sqrt P) (hX1 : 1 < X) :
    ∃ p ∈ g.primeFactors, X < (p:ℝ) := by
  by_contra h
  have hle : ∀ p ∈ g.primeFactors, (p:ℝ) ≤ X := by
    intro p hp
    exact le_of_not_gt (by intro hgt; exact h ⟨p, hp, hgt⟩)
  have hprod : (∏ p ∈ g.primeFactors, (p:ℝ)) = (g:ℝ) := by
    have h := Nat.prod_primeFactors_of_squarefree hsq
    rw [← Nat.cast_prod, h]
  have hX1le : (1:ℝ) ≤ X := le_of_lt hX1
  have hprod_le : (∏ p ∈ g.primeFactors, (p:ℝ)) ≤ X^(g.primeFactors.card) := by
    calc (∏ p ∈ g.primeFactors, (p:ℝ))
        ≤ ∏ p ∈ g.primeFactors, X := by
          apply Finset.prod_le_prod
          · intro p hp
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos.le
          · intro p hp
            exact hle p hp
      _ = X^(g.primeFactors.card) := Finset.prod_const X
  have hpow_le : X^(g.primeFactors.card) ≤ X^m := by
    exact pow_le_pow_right₀ hX1le (Nat.le_of_lt hcard)
  have hchain : (g:ℝ) ≤ X^m := by
    rw [← hprod]
    exact le_trans hprod_le hpow_le
  have hleP : X^m ≤ Real.sqrt P := hXm
  linarith [hchain, hleP, hP]

/-- Counting bound for divisors with a large prime factor: `#{g≤P₀ : g∣N, ∃p|g, X<p} ≤ Σ_{p|N,X<p} P₀/p`. -/
lemma card_bigPrime_divisor_le (N P₀ : ℕ) (X : ℝ) :
    (((Finset.range (P₀+1)).filter (fun g => 0 < g ∧ g ∣ N)).filter
        (fun g => ∃ p ∈ N.primeFactors, X < (p:ℝ) ∧ p ∣ g)).card
      ≤ ∑ p ∈ N.primeFactors.filter (fun p : ℕ => X < (p:ℝ)), P₀ / p := by
  set S : Finset ℕ := (Finset.range (P₀+1)).filter (fun g => 0 < g ∧ g ∣ N) with hS
  let PX : Finset ℕ := N.primeFactors.filter (fun p : ℕ => X < (p:ℝ))
  have hunion : S.filter (fun g => ∃ p ∈ PX, p ∣ g)
      ⊆ PX.biUnion (fun p => S.filter (fun g => p ∣ g)) := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨hgS, hpex⟩ := hg
    obtain ⟨p, hpPX, hpdvd⟩ := hpex
    rw [Finset.mem_biUnion]
    refine ⟨p, hpPX, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨hgS, hpdvd⟩
  have hcard_le := Finset.card_le_card hunion
  have hbUnion := Finset.card_biUnion_le (s := PX) (t := fun p => S.filter (fun g => p ∣ g))
  have hper : ∀ p ∈ PX, (S.filter (fun g => p ∣ g)).card ≤ P₀ / p := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpmem, _⟩ := hp
    rw [Nat.mem_primeFactors] at hpmem
    obtain ⟨hpp, hpdvdN, -⟩ := hpmem
    have hppos : 0 < p := hpp.pos
    have hsub : S.filter (fun g => p ∣ g) ⊆
        ((Finset.range (P₀ / p + 1)).filter (fun m => 0 < m)).image (fun m => p * m) := by
      intro g hg
      rw [Finset.mem_filter] at hg
      obtain ⟨hgS, hpdvd⟩ := hg
      rw [hS, Finset.mem_filter, Finset.mem_range] at hgS
      obtain ⟨hgP, hgpos, hgdvdN⟩ := hgS
      obtain ⟨m, hgm⟩ := hpdvd
      rw [Finset.mem_image]
      refine ⟨m, ?_, hgm.symm⟩
      rw [Finset.mem_filter, Finset.mem_range]
      constructor
      · have hg_le : g ≤ P₀ := Nat.lt_succ_iff.mp hgP
        rw [Nat.lt_succ_iff]
        rw [Nat.le_div_iff_mul_le hppos]
        simpa [hgm, Nat.mul_comm] using hg_le
      · rw [hgm] at hgpos
        exact Nat.pos_of_mul_pos_left hgpos
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b hab => Nat.mul_left_cancel hppos hab)] at hcard
    have hcount : ((Finset.range (P₀ / p + 1)).filter (fun m => 0 < m)).card = P₀ / p := by
      have hset : (Finset.range (P₀ / p + 1)).filter (fun m => 0 < m) = (Finset.range (P₀ / p + 1)).erase 0 := by
        ext m
        rw [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hm, hpos⟩
          exact ⟨by intro h0; subst h0; omega, hm⟩
        · rintro ⟨hmne, hm⟩
          exact ⟨hm, by omega⟩
      rw [hset]
      simp
    exact le_trans hcard (le_of_eq hcount)
  have hsum : ∑ p ∈ PX, (S.filter (fun g => p ∣ g)).card ≤ ∑ p ∈ PX, P₀ / p :=
    Finset.sum_le_sum hper
  have hmain : (S.filter (fun g => ∃ p ∈ PX, p ∣ g)).card ≤ ∑ p ∈ PX, P₀ / p :=
    calc (S.filter (fun g => ∃ p ∈ PX, p ∣ g)).card
        ≤ (PX.biUnion (fun p => S.filter (fun g => p ∣ g))).card := hcard_le
      _ ≤ ∑ p ∈ PX, (S.filter (fun g => p ∣ g)).card := hbUnion
      _ ≤ ∑ p ∈ PX, P₀ / p := hsum
  simpa [hS, PX, Finset.mem_filter, and_assoc, and_left_comm, and_comm] using hmain

/-- Counting bound for squarefree divisors with `√P < g` and `ω(g) < m`: `≤ P·logN/(X·logX)` (`X^m ≤ √P`). -/
lemma count_sqrt_lt_card_lt_le (N P m : ℕ) (X : ℝ) (hN : 3 ≤ N) (hX1 : 1 < X)
    (hXm : X^m ≤ Real.sqrt (P : ℝ)) :
    ((((Finset.range (P+1)).filter (fun g : ℕ => 0 < g ∧ Squarefree g ∧ g ∣ N)).filter
        (fun g : ℕ => Real.sqrt (P:ℝ) < (g:ℝ) ∧ g.primeFactors.card < m)).card : ℝ)
      ≤ (P : ℝ) * (Real.log (N:ℝ)) / (X * Real.log X) := by
  set G : Finset ℕ := (Finset.range (P+1)).filter (fun g : ℕ => 0 < g ∧ Squarefree g ∧ g ∣ N) with hG
  set Gsmall : Finset ℕ := G.filter (fun g : ℕ => Real.sqrt (P:ℝ) < (g:ℝ) ∧ g.primeFactors.card < m) with hGsmall
  have hsub : Gsmall ⊆ G.filter (fun g => ∃ p ∈ N.primeFactors, X < (p:ℝ) ∧ p ∣ g) := by
    intro g hg
    rw [hGsmall, Finset.mem_filter] at hg
    obtain ⟨hgG, hgcond⟩ := hg
    rw [hG, Finset.mem_filter, Finset.mem_range] at hgG
    obtain ⟨hgP, hgpos, hsq, hgdvdN⟩ := hgG
    obtain ⟨hsqrt, hcard_lt⟩ := hgcond
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [hG, Finset.mem_filter, Finset.mem_range]
      exact ⟨hgP, hgpos, hsq, hgdvdN⟩
    · have hex := exists_prime_gt_of_sqrt_lt (P := (P:ℝ)) (X := X)
        hsq hgpos hsqrt hcard_lt hXm hX1
      obtain ⟨p, hpmem, hpX⟩ := hex
      refine ⟨p, ?_, ⟨hpX, ?_⟩⟩
      · rw [Nat.mem_primeFactors]
        rw [Nat.mem_primeFactors] at hpmem
        obtain ⟨hpp, hpdvdg, -⟩ := hpmem
        exact ⟨hpp, dvd_trans hpdvdg hgdvdN, by omega⟩
      · rw [Nat.mem_primeFactors] at hpmem
        exact hpmem.2.1
  have hcard := Finset.card_le_card hsub
  have hB := card_bigPrime_divisor_le N P X
  have hB' : (G.filter (fun g => ∃ p ∈ N.primeFactors, X < (p:ℝ) ∧ p ∣ g)).card
      ≤ ∑ p ∈ N.primeFactors.filter (fun p : ℕ => X < (p:ℝ)), P / p := by
    have hsub : G.filter (fun g => ∃ p ∈ N.primeFactors, X < (p:ℝ) ∧ p ∣ g)
        ⊆ ((Finset.range (P+1)).filter (fun g => 0 < g ∧ g ∣ N)).filter
            (fun g => ∃ p ∈ N.primeFactors, X < (p:ℝ) ∧ p ∣ g) := by
      intro g hg
      rw [Finset.mem_filter] at hg
      obtain ⟨hgG, hpex⟩ := hg
      rw [hG, Finset.mem_filter, Finset.mem_range] at hgG
      obtain ⟨hgP, hgpos, hsq, hgdvdN⟩ := hgG
      rw [Finset.mem_filter]
      refine ⟨?_, hpex⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hgP, hgpos, hgdvdN⟩
    exact le_trans (Finset.card_le_card hsub) hB
  have hcardR : (Gsmall.card : ℝ) ≤
      ∑ p ∈ N.primeFactors.filter (fun p : ℕ => X < (p:ℝ)), (P : ℝ) / (p : ℝ) := by
    have h1 : (Gsmall.card : ℝ) ≤ (∑ p ∈ N.primeFactors.filter (fun p : ℕ => X < (p:ℝ)), P / p : ℕ) := by
      exact_mod_cast (le_trans hcard hB')
    have h2 : ((∑ p ∈ N.primeFactors.filter (fun p : ℕ => X < (p:ℝ)), P / p : ℕ) : ℝ)
        ≤ ∑ p ∈ N.primeFactors.filter (fun p : ℕ => X < (p:ℝ)), (P : ℝ) / (p : ℝ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_le_sum
      intro p hp
      exact Nat.cast_div_le
    exact le_trans h1 h2
  have hsum_inv := sum_inv_primeFactors_gt_le_gen N X hN hX1
  have hfac : (∑ p ∈ N.primeFactors.filter (fun p : ℕ => X < (p:ℝ)), (P : ℝ) / (p : ℝ))
      = (P : ℝ) * (∑ p ∈ N.primeFactors.filter (fun p : ℕ => X < (p:ℝ)), (1 : ℝ) / (p : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  calc (Gsmall.card : ℝ)
      ≤ ∑ p ∈ N.primeFactors.filter (fun p : ℕ => X < (p:ℝ)), (P : ℝ) / (p : ℝ) := hcardR
    _ = (P : ℝ) * (∑ p ∈ N.primeFactors.filter (fun p : ℕ => X < (p:ℝ)), (1 : ℝ) / (p : ℝ)) := hfac
    _ ≤ (P : ℝ) * (Real.log (N:ℝ) / (X * Real.log X)) := by
        apply mul_le_mul_of_nonneg_left hsum_inv
        positivity
    _ = (P : ℝ) * (Real.log (N:ℝ)) / (X * Real.log X) := by ring

/-- Three-part decomposition counting bound for squarefree divisors: `#(g≤P) ≤ √P + (P(1+logP)+1)/2^m + P·logN/(X·logX)`. -/
lemma squarefree_divisor_count_le (N P m : ℕ) (X : ℝ) (hN : 3 ≤ N) (hP : 1 ≤ P)
    (hX1 : 1 < X) (hXm : X^m ≤ Real.sqrt (P : ℝ)) :
    (((Finset.range (P+1)).filter (fun g : ℕ => 0 < g ∧ Squarefree g ∧ g ∣ N)).card : ℝ)
      ≤ (Nat.sqrt P : ℝ)
        + ((P : ℝ) * (1 + Real.log (P:ℝ)) + 1) / (2:ℝ)^m
        + (P : ℝ) * (Real.log (N:ℝ)) / (X * Real.log X) := by
  set G : Finset ℕ := (Finset.range (P+1)).filter (fun g : ℕ => 0 < g ∧ Squarefree g ∧ g ∣ N) with hG
  set Gsmall : Finset ℕ := G.filter (fun g : ℕ => (g:ℝ) ≤ Real.sqrt (P:ℝ)) with hGsmall
  set Gbig : Finset ℕ := G.filter (fun g : ℕ => Real.sqrt (P:ℝ) < (g:ℝ)) with hGbig
  set Gbig_m : Finset ℕ := Gbig.filter (fun g : ℕ => m ≤ g.primeFactors.card) with hGbig_m
  set Gbig_lt : Finset ℕ := Gbig.filter (fun g : ℕ => g.primeFactors.card < m) with hGbig_lt
  have hpart1 : G.card = Gsmall.card + Gbig.card := by
    rw [hGsmall, hGbig]
    have h := Finset.card_filter_add_card_filter_not (s := G) (p := fun g : ℕ => (g:ℝ) ≤ Real.sqrt (P:ℝ))
    simpa [not_le] using h.symm
  have hpart2 : Gbig.card = Gbig_m.card + Gbig_lt.card := by
    rw [hGbig_m, hGbig_lt]
    have h := Finset.card_filter_add_card_filter_not (s := Gbig) (p := fun g : ℕ => m ≤ g.primeFactors.card)
    simpa [not_le] using h.symm
  have hsmall : (Gsmall.card : ℝ) ≤ (Nat.sqrt P : ℝ) := by
    have hsub : Gsmall ⊆ (Finset.range (Nat.sqrt P + 1)).filter (fun g => 0 < g) := by
      intro g hg
      rw [hGsmall, Finset.mem_filter] at hg
      obtain ⟨hgG, hgle⟩ := hg
      rw [hG, Finset.mem_filter, Finset.mem_range] at hgG
      obtain ⟨_, hgpos, _, _⟩ := hgG
      rw [Finset.mem_filter, Finset.mem_range]
      constructor
      · have hgsqrt : g ≤ Nat.sqrt P := by
          have hg2 : (g:ℝ)^2 ≤ (P:ℝ) := by
            have hg0 : (0:ℝ) ≤ (g:ℝ) := by exact_mod_cast (Nat.zero_le g)
            have hP0 : (0:ℝ) ≤ (P:ℝ) := by positivity
            exact (Real.le_sqrt hg0 hP0).mp hgle
          have hg2n : g^2 ≤ P := by
            have : ((g^2 : ℕ) : ℝ) ≤ (P:ℝ) := by simpa [Nat.cast_pow] using hg2
            exact_mod_cast this
          exact (Nat.le_sqrt'.mpr hg2n)
        omega
      · exact hgpos
    have hcard := Finset.card_le_card hsub
    have hcount : (((Finset.range (Nat.sqrt P + 1)).filter (fun g => 0 < g)).card : ℕ) = Nat.sqrt P := by
      rw [show (Finset.range (Nat.sqrt P + 1)).filter (fun g => 0 < g) = Finset.Icc 1 (Nat.sqrt P) from by
        ext g; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega]
      rw [Nat.card_Icc]
      omega
    exact_mod_cast (le_trans hcard (le_of_eq hcount))
  have hbig_m : (Gbig_m.card : ℝ) ≤ ((P : ℝ) * (1 + Real.log (P:ℝ)) + 1) / (2:ℝ)^m := by
    have hsub : Gbig_m ⊆ (Finset.range (P+1)).filter (fun n : ℕ => 0 < n ∧ m ≤ n.primeFactors.card) := by
      intro g hg
      rw [hGbig_m, Finset.mem_filter] at hg
      obtain ⟨hgbig, hge⟩ := hg
      rw [hGbig, Finset.mem_filter] at hgbig
      obtain ⟨hgG, _⟩ := hgbig
      rw [hG, Finset.mem_filter, Finset.mem_range] at hgG
      obtain ⟨hgP, hgpos, _, _⟩ := hgG
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hgP, hgpos, hge⟩
    have hcard := Finset.card_le_card hsub
    have hcardR : (Gbig_m.card : ℝ) ≤
        ((Finset.range (P+1)).filter (fun n : ℕ => 0 < n ∧ m ≤ n.primeFactors.card)).card := by
      exact_mod_cast hcard
    have hmarkov := card_omega_ge_mul_pow_le P m hP
    have hdiv : ((Finset.range (P+1)).filter (fun n : ℕ => 0 < n ∧ m ≤ n.primeFactors.card)).card
        ≤ ((P : ℝ) * (1 + Real.log (P:ℝ)) + 1) / (2:ℝ)^m := by
      have hpos : (0:ℝ) < (2:ℝ)^m := pow_pos (by norm_num) m
      rw [le_div_iff₀ hpos]
      simpa [mul_comm] using hmarkov
    exact le_trans hcardR hdiv
  have hbig_lt : (Gbig_lt.card : ℝ) ≤ (P : ℝ) * (Real.log (N:ℝ)) / (X * Real.log X) := by
    have hle := count_sqrt_lt_card_lt_le N P m X hN hX1 hXm
    simpa [hGbig_lt, hGbig, hG, Finset.filter_filter, and_assoc, and_left_comm, and_comm] using hle
  calc (((Finset.range (P+1)).filter (fun g : ℕ => 0 < g ∧ Squarefree g ∧ g ∣ N)).card : ℝ)
      = (G.card : ℝ) := by rw [hG]
    _ = (Gsmall.card : ℝ) + (Gbig.card : ℝ) := by rw [hpart1]; norm_num
    _ = (Gsmall.card : ℝ) + ((Gbig_m.card : ℝ) + (Gbig_lt.card : ℝ)) := by rw [hpart2]; norm_num
    _ ≤ (Nat.sqrt P : ℝ) + ((P : ℝ) * (1 + Real.log (P:ℝ)) + 1) / (2:ℝ)^m
          + (P : ℝ) * (Real.log (N:ℝ)) / (X * Real.log X) := by
        linarith [hsmall, hbig_m, hbig_lt]

/-- `1 ≤ log(log N)` (`N ≥ 1000`). -/
lemma one_le_log_log {N : ℕ} (hN : 1000 ≤ N) : (1:ℝ) ≤ Real.log (Real.log (N:ℝ)) := by
  have he_lt_3 : (Real.exp 1 : ℝ) < (3:ℝ) := Real.exp_one_lt_three
  have hexp3_le_27 : (Real.exp 3 : ℝ) ≤ (27:ℝ) := by
    have h : (Real.exp 3 : ℝ) = (Real.exp 1 : ℝ)^3 := by
      rw [show (3:ℝ) = (1:ℝ) + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      ring
    rw [h]
    exact le_trans (pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt he_lt_3) 3)
      (by norm_num : (3:ℝ)^3 ≤ (27:ℝ))
  have hexp_e_le_1000 : (Real.exp (Real.exp 1) : ℝ) ≤ (1000:ℝ) := by
    have hexp_e_lt_exp3 : (Real.exp (Real.exp 1) : ℝ) < (Real.exp 3 : ℝ) := Real.exp_lt_exp.mpr he_lt_3
    exact le_trans (le_of_lt hexp_e_lt_exp3) (le_trans hexp3_le_27 (by norm_num : (27:ℝ) ≤ (1000:ℝ)))
  have hlogN_ge : (Real.exp 1 : ℝ) ≤ Real.log (N:ℝ) := by
    have hNexp : (Real.exp (Real.exp 1) : ℝ) ≤ (N:ℝ) := le_trans hexp_e_le_1000 (by exact_mod_cast hN)
    have hmono := Real.log_le_log (Real.exp_pos (Real.exp 1 : ℝ)) hNexp
    simpa [Real.log_exp] using hmono
  have hmain := Real.log_le_log (Real.exp_pos 1) hlogN_ge
  simpa [Real.log_exp] using hmain

/-- `log x ≤ 8·x^(1/8)` (`x>0`). -/
lemma log_le_eight_rpow {x : ℝ} (hx : 0 < x) : Real.log x ≤ 8 * x^(1/8:ℝ) := by
  have hx8 : (0:ℝ) < x^(1/8:ℝ) := Real.rpow_pos_of_pos hx (1/8:ℝ)
  have hpow : x = (x^(1/8:ℝ))^(8:ℝ) := by
    have h : (x^(1/8:ℝ))^(8:ℝ) = x := by
      rw [← Real.rpow_mul (le_of_lt hx) (1/8:ℝ) (8:ℝ)]
      have : (1/8:ℝ) * 8 = 1 := by norm_num
      rw [this, Real.rpow_one]
    exact h.symm
  calc Real.log x
      = Real.log ((x^(1/8:ℝ))^(8:ℝ)) := congrArg Real.log hpow
    _ = 8 * Real.log (x^(1/8:ℝ)) := by rw [Real.log_rpow hx8 (8:ℝ)]
    _ ≤ 8 * x^(1/8:ℝ) := by
        apply mul_le_mul_of_nonneg_left
        · exact le_trans (Real.log_le_sub_one_of_pos hx8) (by linarith)
        · norm_num

/-- `log x ≤ 4·x^(1/4)` (`x>0`). -/
lemma log_le_four_rpow {x : ℝ} (hx : 0 < x) : Real.log x ≤ 4 * x^(1/4:ℝ) := by
  have hx4 : (0:ℝ) < x^(1/4:ℝ) := Real.rpow_pos_of_pos hx (1/4:ℝ)
  have hpow : x = (x^(1/4:ℝ))^(4:ℝ) := by
    have h : (x^(1/4:ℝ))^(4:ℝ) = x := by
      rw [← Real.rpow_mul (le_of_lt hx) (1/4:ℝ) (4:ℝ)]
      have : (1/4:ℝ) * 4 = 1 := by norm_num
      rw [this, Real.rpow_one]
    exact h.symm
  calc Real.log x
      = Real.log ((x^(1/4:ℝ))^(4:ℝ)) := congrArg Real.log hpow
    _ = 4 * Real.log (x^(1/4:ℝ)) := by rw [Real.log_rpow hx4 (4:ℝ)]
    _ ≤ 4 * x^(1/4:ℝ) := by
        apply mul_le_mul_of_nonneg_left
        · exact le_trans (Real.log_le_sub_one_of_pos hx4) (by linarith)
        · norm_num

/-- `log x ≤ 16·x^(1/16)` (`x>0`). -/
lemma log_le_sixteen_rpow {x : ℝ} (hx : 0 < x) : Real.log x ≤ 16 * x^(1/16:ℝ) := by
  have hx16 : (0:ℝ) < x^(1/16:ℝ) := Real.rpow_pos_of_pos hx (1/16:ℝ)
  have hpow : x = (x^(1/16:ℝ))^(16:ℝ) := by
    have h : (x^(1/16:ℝ))^(16:ℝ) = x := by
      rw [← Real.rpow_mul (le_of_lt hx) (1/16:ℝ) (16:ℝ)]
      have : (1/16:ℝ) * 16 = 1 := by norm_num
      rw [this, Real.rpow_one]
    exact h.symm
  calc Real.log x
      = Real.log ((x^(1/16:ℝ))^(16:ℝ)) := congrArg Real.log hpow
    _ = 16 * Real.log (x^(1/16:ℝ)) := by rw [Real.log_rpow hx16 (16:ℝ)]
    _ ≤ 16 * x^(1/16:ℝ) := by
        apply mul_le_mul_of_nonneg_left
        · exact le_trans (Real.log_le_sub_one_of_pos hx16) (by linarith)
        · norm_num

/-- The squarefree-divisor count is `o(P/(logN)^A)` for every A>0. -/
lemma squarefree_divisor_count_small (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (((Finset.range (Nat.floor (paramP N) + 1)).filter
          (fun g : ℕ => 0 < g ∧ Squarefree g ∧ g ∣ N)).card : ℝ)
        ≤ C * (Nat.floor (paramP N) : ℝ) / (Real.log (N:ℝ))^A := by
  let B : ℝ := 10000 * (A + 1)^2 + 10000
  let N₀ : ℕ := Nat.floor (Real.exp (B^(8:ℝ))) + 1000
  refine ⟨300, by norm_num, N₀, ?_⟩
  intro N hN
  have hN3 : 3 ≤ N := by omega
  set P : ℕ := Nat.floor (paramP N) with hPdef
  set L : ℝ := Real.log (N:ℝ) with hLdef
  set LL : ℝ := Real.log L with hLLdef
  set X : ℝ := L^(A+1) with hXdef
  set m : ℕ := Nat.floor (L^(1/4:ℝ) / (4 * (A + 1) * LL)) with hmdef
  have hPpos : (0:ℝ) < paramP N := paramP_pos N
  have hP1 : 1 ≤ P := by
    rw [hPdef]
    have hfloor_pos : 0 < Nat.floor (paramP N) := Nat.floor_pos.mpr (paramP_ge_one N)
    simpa using (Nat.succ_le_of_lt hfloor_pos)
  have hP_le_paramP : (P:ℝ) ≤ paramP N := by
    rw [hPdef]
    exact Nat.floor_le (le_of_lt hPpos)
  have hL1 : (1:ℝ) < L := by
    have hlog3 : (1:ℝ) < Real.log 3 := by
      rw [← Real.log_exp (1:ℝ)]
      exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    exact lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
  have hLpos : (0:ℝ) < L := by linarith
  have hLLpos : (0:ℝ) < LL := by rw [hLLdef]; exact Real.log_pos hL1
  have hX1 : 1 < X := by
    rw [hXdef]
    exact Real.one_lt_rpow hL1 (by linarith : (0:ℝ) < A + 1)
  -- key: L ≥ B^8, hence B ≤ L^(1/8)
  have hL_B8 : B^(8:ℝ) ≤ L := by
    rw [hLdef]
    have hN0 : (Real.exp (B^(8:ℝ)) : ℝ) ≤ (N₀:ℝ) := by
      dsimp [N₀]
      have hlt := Nat.lt_floor_add_one (Real.exp (B^(8:ℝ)))
      have hcast : ((Nat.floor (Real.exp (B^(8:ℝ))) + 1000 : ℕ) : ℝ) = (Nat.floor (Real.exp (B^(8:ℝ))) : ℝ) + 1000 := by norm_num
      rw [hcast]
      linarith [hlt, (by norm_num : (1:ℝ) ≤ (1000:ℝ))]
    have hNle : (N₀:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    have hExpN : (Real.exp (B^(8:ℝ)) : ℝ) ≤ (N:ℝ) := le_trans hN0 hNle
    have hmono := Real.log_le_log (Real.exp_pos (B^(8:ℝ))) hExpN
    simpa [Real.log_exp] using hmono
  have hB_le_L18 : B ≤ L^(1/8:ℝ) := by
    have hmono := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ B^(8:ℝ)) hL_B8 (by norm_num : (0:ℝ) ≤ (1/8:ℝ))
    have hB8 : (B^(8:ℝ))^(1/8:ℝ) = B := by
      rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ B) (8:ℝ) (1/8:ℝ)]
      have : (8:ℝ) * (1/8:ℝ) = 1 := by norm_num
      rw [this, Real.rpow_one]
    rw [← hB8]
    exact hmono
  have hLL_le : LL ≤ 8 * L^(1/8:ℝ) := by
    rw [hLLdef]
    exact log_le_eight_rpow hLpos
  -- L^(1/4) ≥ 16(A+1)^2·LL + 16
  have hA2_le : (16:ℝ) * (A+1)^2 ≤ L^(1/8:ℝ) / 16 := by
    have h1 : (16:ℝ) * (A+1)^2 ≤ B / 16 := by
      unfold B
      nlinarith [show (0:ℝ) ≤ (A+1)^2 by positivity]
    have h2 : B / 16 ≤ L^(1/8:ℝ) / 16 := by
      nlinarith [hB_le_L18]
    exact le_trans h1 h2
  have hterm : (16:ℝ) * (A+1)^2 * LL ≤ L^(1/4:ℝ) / 2 := by
    calc (16:ℝ) * (A+1)^2 * LL
        ≤ (L^(1/8:ℝ) / 16) * (8 * L^(1/8:ℝ)) := by
            exact mul_le_mul hA2_le hLL_le (by positivity) (by positivity)
      _ = (1/2:ℝ) * L^(1/4:ℝ) := by
          have hsq : L^(1/8:ℝ) * L^(1/8:ℝ) = L^(1/4:ℝ) := by
            rw [← Real.rpow_add hLpos (1/8:ℝ) (1/8:ℝ)]
            congr 1; norm_num
          calc L^(1/8:ℝ) / 16 * (8 * L^(1/8:ℝ))
              = (1/2:ℝ) * (L^(1/8:ℝ) * L^(1/8:ℝ)) := by ring
            _ = (1/2:ℝ) * L^(1/4:ℝ) := by rw [hsq]
      _ = L^(1/4:ℝ) / 2 := by ring
  have h16_le : (16:ℝ) ≤ L^(1/4:ℝ) / 2 := by
    have hL18_32 : (32:ℝ) ≤ L^(1/8:ℝ) := by
      exact le_trans (by unfold B; nlinarith [show (0:ℝ) ≤ (A+1)^2 by positivity] : (32:ℝ) ≤ B) hB_le_L18
    have hL14_32 : (32:ℝ) ≤ L^(1/4:ℝ) := by
      exact le_trans hL18_32 (Real.rpow_le_rpow_of_exponent_le (le_of_lt hL1) (by norm_num : (1/8:ℝ) ≤ (1/4:ℝ)))
    linarith
  have hLbig : (16:ℝ) * (A+1)^2 * LL + 16 ≤ L^(1/4:ℝ) := by
    linarith [hterm, h16_le]
  -- exp(L^(1/4)/4) ≤ √P
  have hsqrt_le : Real.exp (L^(1/4:ℝ) / 4) ≤ Real.sqrt (P:ℝ) := by
    have hparamP_eq : paramP N = Real.exp (L^(1/4:ℝ)) := by
      have hlog : Real.log (paramP N) = L^(1/4:ℝ) := by
        rw [hLdef]
        exact log_paramP N
      calc paramP N = Real.exp (Real.log (paramP N)) := (Real.exp_log hPpos).symm
        _ = Real.exp (L^(1/4:ℝ)) := by rw [hlog]
    have hExp2 : (2:ℝ) ≤ Real.exp (L^(1/4:ℝ)) := by
      have hL14 : (32:ℝ) ≤ L^(1/4:ℝ) := by linarith [h16_le]
      exact le_trans (le_of_lt Real.exp_one_gt_two) (le_trans (Real.exp_le_exp.mpr (by norm_num : (1:ℝ) ≤ 32)) (Real.exp_le_exp.mpr hL14))
    have hP_ge : (P:ℝ) ≥ Real.exp (L^(1/4:ℝ)) / 2 := by
      have hfloor_lt : paramP N < (P:ℝ) + 1 := by
        rw [hPdef]
        exact Nat.lt_floor_add_one (paramP N)
      have hP_gt : (P:ℝ) > paramP N - 1 := by linarith
      have hP_gt_exp : (P:ℝ) > Real.exp (L^(1/4:ℝ)) - 1 := by
        rw [hparamP_eq] at hP_gt
        exact hP_gt
      have hexp_sub : Real.exp (L^(1/4:ℝ)) - 1 ≥ Real.exp (L^(1/4:ℝ)) / 2 := by
        nlinarith [hExp2, Real.exp_pos (L^(1/4:ℝ))]
      linarith [hP_gt_exp, hexp_sub]
    have hexp_ge_sqrt2 : (Real.sqrt 2 : ℝ) ≤ Real.exp (L^(1/4:ℝ) / 4) := by
      have h8 : (8:ℝ) ≤ L^(1/4:ℝ) / 4 := by linarith [h16_le]
      have hsqrt2_le_exp8 : (Real.sqrt 2 : ℝ) ≤ Real.exp 8 := by
        exact le_trans (by norm_num : (Real.sqrt 2 : ℝ) ≤ 2) (le_trans (le_of_lt Real.exp_one_gt_two) (by norm_num : (Real.exp 1 : ℝ) ≤ Real.exp 8))
      exact le_trans hsqrt2_le_exp8 (Real.exp_le_exp.mpr h8)
    have hmain : Real.exp (L^(1/4:ℝ) / 4) ≤ Real.exp (L^(1/4:ℝ) / 2) / Real.sqrt 2 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < Real.sqrt 2)]
      rw [show L^(1/4:ℝ) / 2 = L^(1/4:ℝ) / 4 + L^(1/4:ℝ) / 4 by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left hexp_ge_sqrt2 (by positivity : (0:ℝ) ≤ Real.exp (L^(1/4:ℝ) / 4))
    have hsqrt_exp : Real.sqrt (Real.exp (L^(1/4:ℝ)) / 2) = Real.exp (L^(1/4:ℝ) / 2) / Real.sqrt 2 := by
      have hsqrt_exp' : Real.sqrt (Real.exp (L^(1/4:ℝ))) = Real.exp (L^(1/4:ℝ) / 2) := by
        have hsq : (Real.exp (L^(1/4:ℝ) / 2))^2 = Real.exp (L^(1/4:ℝ)) := by
          calc (Real.exp (L^(1/4:ℝ) / 2))^2
              = Real.exp (L^(1/4:ℝ) / 2) * Real.exp (L^(1/4:ℝ) / 2) := by ring
            _ = Real.exp (L^(1/4:ℝ) / 2 + L^(1/4:ℝ) / 2) := (Real.exp_add (L^(1/4:ℝ) / 2) (L^(1/4:ℝ) / 2)).symm
            _ = Real.exp (L^(1/4:ℝ)) := by congr 1; ring
        rw [← hsq, Real.sqrt_sq_eq_abs]
        exact abs_of_pos (Real.exp_pos (L^(1/4:ℝ) / 2))
      rw [Real.sqrt_div (by positivity : (0:ℝ) ≤ Real.exp (L^(1/4:ℝ))) (2:ℝ), hsqrt_exp']
    calc Real.exp (L^(1/4:ℝ) / 4)
        ≤ Real.exp (L^(1/4:ℝ) / 2) / Real.sqrt 2 := hmain
      _ = Real.sqrt (Real.exp (L^(1/4:ℝ)) / 2) := hsqrt_exp.symm
      _ ≤ Real.sqrt (P:ℝ) := by
          exact Real.sqrt_le_sqrt hP_ge
  -- X^m ≤ √P
  have hXm : X^m ≤ Real.sqrt (P:ℝ) := by
    have hmle : (m:ℝ) ≤ L^(1/4:ℝ) / (4 * (A+1) * LL) := by
      rw [hmdef]
      exact Nat.floor_le (div_nonneg (Real.rpow_nonneg (le_of_lt hLpos) (1/4:ℝ)) (by positivity))
    have hAm : ((m:ℝ) * (A+1)) * LL ≤ L^(1/4:ℝ) / 4 := by
      have h1 := mul_le_mul_of_nonneg_right hmle (by positivity : (0:ℝ) ≤ (A+1) * LL)
      calc ((m:ℝ) * (A+1)) * LL
          = (m:ℝ) * ((A+1) * LL) := by ring
        _ ≤ (L^(1/4:ℝ) / (4 * (A+1) * LL)) * ((A+1) * LL) := h1
        _ = L^(1/4:ℝ) / 4 := by
          have hden : (A+1) * LL ≠ 0 := by
            have hpos : (0:ℝ) < (A+1) * LL := by positivity
            exact ne_of_gt hpos
          field_simp [hden]
    have hlogX : Real.log X = (A+1) * LL := by
      rw [hXdef, Real.log_rpow hLpos, hLLdef]
    have hXm_le : X^m ≤ Real.exp (L^(1/4:ℝ) / 4) := by
      have hXpos : (0:ℝ) < X := by rw [hXdef]; exact Real.rpow_pos_of_pos hLpos (A+1)
      have hXm_eq : X^m = Real.exp ((m:ℝ) * Real.log X) := by
        have hXmpos : (0:ℝ) < X^m := by positivity
        calc X^m = Real.exp (Real.log (X^m)) := (Real.exp_log hXmpos).symm
          _ = Real.exp ((m:ℝ) * Real.log X) := by
              congr 1
              rw [(Real.rpow_natCast X m).symm, Real.log_rpow hXpos (m:ℝ)]
      rw [hXm_eq, hlogX]
      exact Real.exp_le_exp.mpr (by simpa [mul_assoc] using hAm)
    exact le_trans hXm_le hsqrt_le
  have hdecomp := squarefree_divisor_count_le N P m X hN3 hP1 hX1 hXm
  have h1 : (Nat.sqrt P : ℝ) ≤ (100:ℝ) * (P:ℝ) / L^A := by
    have hLpowpos' : (0:ℝ) < L^A := Real.rpow_pos_of_pos hLpos A
    rw [le_div_iff₀ hLpowpos']
    have hsqrt_le_sqrtP : (Nat.sqrt P : ℝ) ≤ Real.sqrt (P:ℝ) := by
      have hsq : ((Nat.sqrt P : ℝ)^2 ≤ (P:ℝ)) := by
        exact_mod_cast (Nat.sqrt_le' P)
      exact (Real.le_sqrt (by positivity : (0:ℝ) ≤ (Nat.sqrt P : ℝ)) (by positivity : (0:ℝ) ≤ (P:ℝ))).mpr hsq
    have hLpow_le_sqrtP : L^A ≤ Real.sqrt (P:ℝ) := by
      have hAL : A * LL ≤ L^(1/4:ℝ) / 4 := by
        have hA2 : A ≤ (A+1)^2 := by nlinarith [hA]
        have hstep : (16:ℝ) * (A+1)^2 * LL ≤ L^(1/4:ℝ) := by
          nlinarith [hLbig]
        nlinarith [hA2, hstep, (by positivity : (0:ℝ) ≤ LL)]
      have hLA : L^A = Real.exp (A * LL) := by
        have hLposA : (0:ℝ) < L^A := Real.rpow_pos_of_pos hLpos A
        calc L^A = Real.exp (Real.log (L^A)) := (Real.exp_log hLposA).symm
          _ = Real.exp (A * LL) := by
              congr 1
              rw [Real.log_rpow hLpos A, hLLdef]
      rw [hLA]
      exact le_trans (Real.exp_le_exp.mpr hAL) hsqrt_le
    have hP_le : (Nat.sqrt P : ℝ) * L^A ≤ (Real.sqrt (P:ℝ)) * Real.sqrt (P:ℝ) := by
      exact mul_le_mul hsqrt_le_sqrtP hLpow_le_sqrtP (by positivity) (by positivity : (0:ℝ) ≤ Real.sqrt (P:ℝ))
    have hsqrt_sq : (Real.sqrt (P:ℝ)) * Real.sqrt (P:ℝ) = (P:ℝ) := by
      rw [← sq, Real.sq_sqrt (by positivity : (0:ℝ) ≤ (P:ℝ))]
    have hP_le100 : (P:ℝ) ≤ (100:ℝ) * (P:ℝ) := by
      have hPpos'' : (0:ℝ) ≤ (P:ℝ) := by positivity
      nlinarith [hPpos'']
    linarith [hP_le, hsqrt_sq, hP_le100]
  have h2 : ((P:ℝ) * (1 + Real.log (P:ℝ)) + 1) / (2:ℝ)^m ≤ (100:ℝ) * (P:ℝ) / L^A := by
    have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hx_ge2 : (2:ℝ) ≤ L^(1/4:ℝ) / (4 * (A+1) * LL) := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 4 * (A+1) * LL)]
      have hbig : (16:ℝ) * (A+1)^2 * LL ≤ L^(1/4:ℝ) := by nlinarith [hLbig]
      have hA1 : (1:ℝ) ≤ A + 1 := by linarith
      have h8 : (8:ℝ) * (A+1) * LL ≤ (16:ℝ) * (A+1)^2 * LL := by
        have hle : (8:ℝ) ≤ 16 * (A+1) := by nlinarith
        have h := mul_le_mul_of_nonneg_right hle (by positivity : (0:ℝ) ≤ (A+1) * LL)
        simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using h
      nlinarith [le_trans h8 hbig]
    have h2m : (2:ℝ)^m ≥ Real.exp ((L^(1/4:ℝ) / (4 * (A+1) * LL) - 1) * Real.log 2) := by
      exact two_pow_floor_ge_exp (le_trans (by norm_num : (1:ℝ) ≤ 2) hx_ge2)
    have hL14_C : (2048:ℝ) * (A+1) * (A + 1/4) / Real.log 2 ≤ L^(1/8:ℝ) := by
      have hB_lower : (10000:ℝ) * (A+1)^2 ≤ B := by unfold B; nlinarith [show (0:ℝ) ≤ (A+1)^2 by positivity]
      have hfinal : (2048:ℝ) * (A+1) * (A + 1/4) / Real.log 2 ≤ (10000:ℝ) * (A+1)^2 := by
        rw [div_le_iff₀ hlog2pos]
        have hA1 : (0:ℝ) ≤ A + 1 := by linarith
        nlinarith [Real.log_two_gt_d9, hA1]
      exact le_trans hfinal (le_trans hB_lower hB_le_L18)
    have hexp_ge : Real.exp ((L^(1/4:ℝ) / (4 * (A+1) * LL) - 1) * Real.log 2) ≥ (3:ℝ) / 100 * Real.exp ((A + 1/4) * LL) := by
      have hLL16 : LL ≤ 16 * L^(1/16:ℝ) := by
        rw [hLLdef]
        exact log_le_sixteen_rpow hLpos
      have hLL2 : LL^2 ≤ 256 * L^(1/8:ℝ) := by
        have h := mul_le_mul hLL16 hLL16 (by positivity) (by positivity : (0:ℝ) ≤ 16 * L^(1/16:ℝ))
        have hsq : (L^(1/16:ℝ)) * (L^(1/16:ℝ)) = L^(1/8:ℝ) := by
          rw [← Real.rpow_add hLpos (1/16:ℝ) (1/16:ℝ)]
          congr 1; norm_num
        have h16sq : (16:ℝ) * L^(1/16:ℝ) * (16 * L^(1/16:ℝ)) = 256 * L^(1/8:ℝ) := by
          calc (16:ℝ) * L^(1/16:ℝ) * (16 * L^(1/16:ℝ)) = 256 * (L^(1/16:ℝ) * L^(1/16:ℝ)) := by ring
            _ = 256 * L^(1/8:ℝ) := by rw [hsq]
        calc LL^2 = LL * LL := by ring
          _ ≤ 16 * L^(1/16:ℝ) * (16 * L^(1/16:ℝ)) := h
          _ = 256 * L^(1/8:ℝ) := h16sq
      have hkey : (8:ℝ) * (A+1) * (A + 1/4) * LL^2 ≤ L^(1/4:ℝ) * Real.log 2 := by
        have h1' : (8:ℝ) * (A+1) * (A + 1/4) * LL^2 ≤ (8:ℝ) * (A+1) * (A + 1/4) * (256 * L^(1/8:ℝ)) := by
          exact mul_le_mul_of_nonneg_left hLL2 (by positivity)
        have h2' : (8:ℝ) * (A+1) * (A + 1/4) * (256 * L^(1/8:ℝ)) ≤ L^(1/4:ℝ) * Real.log 2 := by
          have h : (2048:ℝ) * (A+1) * (A + 1/4) ≤ L^(1/8:ℝ) * Real.log 2 := by
            rw [div_le_iff₀ hlog2pos] at hL14_C
            nlinarith [hL14_C]
          have hL18pos : (0:ℝ) < L^(1/8:ℝ) := Real.rpow_pos_of_pos hLpos (1/8:ℝ)
          have hmul : (2048:ℝ) * (A+1) * (A + 1/4) * L^(1/8:ℝ) ≤ (L^(1/8:ℝ) * Real.log 2) * L^(1/8:ℝ) := by
            exact mul_le_mul_of_nonneg_right h (le_of_lt hL18pos)
          have hsqL : L^(1/8:ℝ) * L^(1/8:ℝ) = L^(1/4:ℝ) := by
            rw [← Real.rpow_add hLpos (1/8:ℝ) (1/8:ℝ)]
            congr 1; norm_num
          calc (8:ℝ) * (A+1) * (A + 1/4) * (256 * L^(1/8:ℝ))
              = (2048:ℝ) * (A+1) * (A + 1/4) * L^(1/8:ℝ) := by ring
            _ ≤ (L^(1/8:ℝ) * Real.log 2) * L^(1/8:ℝ) := hmul
            _ = L^(1/4:ℝ) * Real.log 2 := by
              calc L^(1/8:ℝ) * Real.log 2 * L^(1/8:ℝ)
                  = (L^(1/8:ℝ) * L^(1/8:ℝ)) * Real.log 2 := by ring
                _ = L^(1/4:ℝ) * Real.log 2 := by rw [hsqL]
        exact le_trans h1' h2'
      have hxhalf_ge : (L^(1/4:ℝ) / (4 * (A+1) * LL)) * Real.log 2 / 2 ≥ (A + 1/4) * LL := by
        have hdenpos : (0:ℝ) < 8 * (A+1) * LL := by positivity
        have hform : (L^(1/4:ℝ) / (4 * (A+1) * LL)) * Real.log 2 / 2 = L^(1/4:ℝ) * Real.log 2 / (8 * (A+1) * LL) := by
          field_simp
          ring
        rw [hform]
        rw [ge_iff_le]
        rw [le_div_iff₀ hdenpos]
        nlinarith [hkey]
      have hxhalf : (L^(1/4:ℝ) / (4 * (A+1) * LL) - 1) * Real.log 2 ≥ (L^(1/4:ℝ) / (4 * (A+1) * LL)) * Real.log 2 / 2 := by
        nlinarith [hx_ge2, hlog2pos]
      have hle : (A + 1/4) * LL + Real.log (3/100) ≤ (L^(1/4:ℝ) / (4 * (A+1) * LL) - 1) * Real.log 2 := by
        have hlogneg : Real.log (3/100) ≤ (0:ℝ) := by
          have h := Real.log_lt_log (by norm_num : (0:ℝ) < 3/100) (by norm_num : (3:ℝ)/100 < 1)
          simpa [Real.log_one] using le_of_lt h
        nlinarith [hxhalf_ge, hxhalf, hlogneg]
      have h1 := Real.exp_le_exp.mpr hle
      rw [Real.exp_add] at h1
      rw [Real.exp_log (by norm_num : (0:ℝ) < 3/100)] at h1
      ring_nf at h1 ⊢
      exact h1
    have h2m_ge : (2:ℝ)^m ≥ (3:ℝ) / 100 * L^(1/4:ℝ) * L^A := by
      have hLA : L^A = Real.exp (A * LL) := by
        have hLposA : (0:ℝ) < L^A := Real.rpow_pos_of_pos hLpos A
        calc L^A = Real.exp (Real.log (L^A)) := (Real.exp_log hLposA).symm
          _ = Real.exp (A * LL) := by congr 1; rw [Real.log_rpow hLpos A, hLLdef]
      have hL14_exp : L^(1/4:ℝ) = Real.exp (LL / 4) := by
        have h : Real.log (L^(1/4:ℝ)) = LL / 4 := by
          rw [Real.log_rpow hLpos (1/4:ℝ), hLLdef]
          ring
        exact (Real.exp_log (Real.rpow_pos_of_pos hLpos (1/4:ℝ))).symm.trans (by rw [h])
      calc (2:ℝ)^m
          ≥ Real.exp ((L^(1/4:ℝ) / (4 * (A+1) * LL) - 1) * Real.log 2) := h2m
        _ ≥ (3:ℝ) / 100 * Real.exp ((A + 1/4) * LL) := hexp_ge
        _ = (3:ℝ) / 100 * L^(1/4:ℝ) * L^A := by
            rw [hL14_exp, hLA]
            rw [show (A + 1/4) * LL = LL / 4 + A * LL by ring]
            rw [Real.exp_add]
            ring
    have hPle : (P:ℝ) * (1 + Real.log (P:ℝ)) + 1 ≤ (3:ℝ) * (P:ℝ) * L^(1/4:ℝ) := by
      have hlogP : Real.log (P:ℝ) ≤ L^(1/4:ℝ) := by
        have hPposR : (0:ℝ) < (P:ℝ) := by exact_mod_cast (by omega : 0 < P)
        have hmono := Real.log_le_log hPposR hP_le_paramP
        rw [log_paramP N] at hmono
        simpa [hLdef] using hmono
      have hL14_ge1 : (1:ℝ) ≤ L^(1/4:ℝ) := by linarith [h16_le]
      have hPposR : (0:ℝ) ≤ (P:ℝ) := by positivity
      have hP1R : (1:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP1
      have hP_L14 : (1:ℝ) ≤ (P:ℝ) * L^(1/4:ℝ) := by
        simpa using (mul_le_mul hP1R hL14_ge1 (by norm_num : (0:ℝ) ≤ 1) (by positivity : (0:ℝ) ≤ (P:ℝ)))
      nlinarith [hlogP, hL14_ge1, hPposR, hP1R, hP_L14]
    calc ((P:ℝ) * (1 + Real.log (P:ℝ)) + 1) / (2:ℝ)^m
        ≤ ((3:ℝ) * (P:ℝ) * L^(1/4:ℝ)) / (2:ℝ)^m := by
            exact div_le_div_of_nonneg_right hPle (by positivity)
      _ ≤ ((3:ℝ) * (P:ℝ) * L^(1/4:ℝ)) / ((3:ℝ) / 100 * L^(1/4:ℝ) * L^A) := by
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2m_ge
      _ = (100:ℝ) * (P:ℝ) / L^A := by
            have hL14pos : (0:ℝ) < L^(1/4:ℝ) := Real.rpow_pos_of_pos hLpos (1/4:ℝ)
            have hLApos : (0:ℝ) < L^A := Real.rpow_pos_of_pos hLpos A
            field_simp [hL14pos.ne', hLApos.ne']
  have h3 : (P:ℝ) * L / (X * Real.log X) ≤ (100:ℝ) * (P:ℝ) / L^A := by
    have hlogX : Real.log X = (A+1) * LL := by
      rw [hXdef, Real.log_rpow hLpos, hLLdef]
    have hLL1 : (1:ℝ) ≤ LL := by
      rw [hLLdef]
      exact one_le_log_log (by omega)
    have hA1 : (1:ℝ) ≤ A + 1 := by linarith
    have hAL1 : (1:ℝ) ≤ (A+1) * LL := by
      simpa using (mul_le_mul hA1 hLL1 (by norm_num : (0:ℝ) ≤ 1) (by linarith : (0:ℝ) ≤ A + 1))
    have hlogX1 : (1:ℝ) ≤ Real.log X := by rw [hlogX]; exact hAL1
    have hPpos' : (0:ℝ) < (P:ℝ) := by exact_mod_cast (by omega : 0 < P)
    have hLpowpos : (0:ℝ) < L^A := Real.rpow_pos_of_pos hLpos A
    have hXpos : (0:ℝ) < X := by rw [hXdef]; exact Real.rpow_pos_of_pos hLpos (A+1)
    have hlogXpos : (0:ℝ) < Real.log X := lt_of_lt_of_le (by norm_num) hlogX1
    rw [div_le_div_iff₀ (mul_pos hXpos hlogXpos) hLpowpos]
    have hLX : L * L^A = X := by
      have h := Real.rpow_add hLpos (1:ℝ) A
      rw [Real.rpow_one] at h
      rw [show (1:ℝ) + A = A + 1 by ring] at h
      rw [hXdef]
      exact h.symm
    have hmain : (P:ℝ) * X ≤ (100:ℝ) * Real.log X * ((P:ℝ) * X) := by
      have hPXpos : (0:ℝ) < (P:ℝ) * X := mul_pos hPpos' hXpos
      exact le_mul_of_one_le_left (le_of_lt hPXpos) (by nlinarith [hlogX1] : (1:ℝ) ≤ 100 * Real.log X)
    simpa [mul_assoc, mul_left_comm, mul_comm, hLX] using hmain
  have htotal : (((Finset.range (P+1)).filter (fun g : ℕ => 0 < g ∧ Squarefree g ∧ g ∣ N)).card : ℝ)
      ≤ (300:ℝ) * (P:ℝ) / (Real.log (N:ℝ))^A := by
    rw [hLdef] at h1 h2 h3
    calc (((Finset.range (P+1)).filter (fun g : ℕ => 0 < g ∧ Squarefree g ∧ g ∣ N)).card : ℝ)
        ≤ (Nat.sqrt P : ℝ) + ((P:ℝ) * (1 + Real.log (P:ℝ)) + 1) / (2:ℝ)^m
            + (P:ℝ) * (Real.log (N:ℝ)) / (X * Real.log X) := hdecomp
      _ ≤ (100:ℝ) * (P:ℝ) / (Real.log (N:ℝ))^A + (100:ℝ) * (P:ℝ) / (Real.log (N:ℝ))^A
            + (100:ℝ) * (P:ℝ) / (Real.log (N:ℝ))^A := by
          linarith [h1, h2, h3]
      _ = (300:ℝ) * (P:ℝ) / (Real.log (N:ℝ))^A := by ring
  simpa [hPdef] using htotal
lemma FejerSumR_o :
    Filter.Tendsto (fun N : ℕ => |FejerSumR N| / (Nat.floor (paramP N) : ℝ)) Filter.atTop (nhds 0) := by
  rcases Goldbach.MainTermSharp.FejerSumR_abs_le_count with ⟨C, K, hC, hK, N1, hb1⟩
  rcases squarefree_divisor_count_small (K+1) (by linarith : (0:ℝ) < K + 1) with ⟨C2, hC2, N2, hb2⟩
  let N0 : ℕ := max N1 (max N2 3)
  have hb_le : ∀ᶠ N : ℕ in Filter.atTop,
      |FejerSumR N| / (Nat.floor (paramP N) : ℝ)
        ≤ (C * C2 * (2:ℝ)^K) / Real.log (N:ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop N0] with N hN
    have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : N2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have hcount := hb2 N hN2
    have hcount' : (((Finset.range (Nat.floor (paramP N)+1)).filter
          (fun e => 0 < e ∧ e ∣ N ∧ Squarefree e)).card : ℝ)
        ≤ C2 * (Nat.floor (paramP N) : ℝ) / (Real.log (N:ℝ))^(K+1) := by
      simpa [and_assoc, and_left_comm, and_comm] using hcount
    have hb := hb1 N hN1
    have hPpos : (0:ℝ) < (Nat.floor (paramP N) : ℝ) := by
      exact_mod_cast (by
        have h := paramP_ge_one N
        exact Nat.floor_pos.mpr h)
    have hlog1 : (1:ℝ) ≤ Real.log (N:ℝ) := by
      have hN3' : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN3
      have hlog3 : (1:ℝ) ≤ Real.log 3 := by
        have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
        rwa [Real.log_exp] at h
      exact le_trans hlog3 (Real.log_le_log (by norm_num) hN3')
    have hlogpos : (0:ℝ) < Real.log (N:ℝ) := lt_of_lt_of_le (by norm_num) hlog1
    have hbase : (1:ℝ) + Real.log (N:ℝ) ≤ 2 * Real.log (N:ℝ) := by
      nlinarith [hlog1]
    have hpow : (1 + Real.log (N:ℝ))^K ≤ (2:ℝ)^K * (Real.log (N:ℝ))^K := by
      have hmono := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 1 + Real.log (N:ℝ)) hbase (le_of_lt hK)
      have hsplit : (2 * Real.log (N:ℝ))^K = (2:ℝ)^K * (Real.log (N:ℝ))^K := by
        exact Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (le_of_lt hlogpos)
      rw [hsplit] at hmono
      exact hmono
    have hKpow : (Real.log (N:ℝ))^K * Real.log (N:ℝ) = (Real.log (N:ℝ))^(K+1) := by
      have h := Real.rpow_add hlogpos K 1
      simpa [Real.rpow_one] using h.symm
    have hbound : |FejerSumR N| ≤ C * C2 * (2:ℝ)^K * (Nat.floor (paramP N) : ℝ) / Real.log (N:ℝ) := by
      have hden : (Real.log (N:ℝ))^(K+1) ≠ 0 := by
        exact ne_of_gt (Real.rpow_pos_of_pos hlogpos (K+1))
      calc |FejerSumR N|
          ≤ C * (1 + Real.log (N:ℝ))^K * (((Finset.range (Nat.floor (paramP N)+1)).filter
              (fun e => 0 < e ∧ e ∣ N ∧ Squarefree e)).card : ℝ) := hb
        _ ≤ C * ((2:ℝ)^K * (Real.log (N:ℝ))^K) * (((Finset.range (Nat.floor (paramP N)+1)).filter
              (fun e => 0 < e ∧ e ∣ N ∧ Squarefree e)).card : ℝ) := by
            have h1 : C * (1 + Real.log (N:ℝ))^K ≤ C * ((2:ℝ)^K * (Real.log (N:ℝ))^K) := by
              exact mul_le_mul_of_nonneg_left hpow (le_of_lt hC)
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ (((Finset.range (Nat.floor (paramP N)+1)).filter
              (fun e => 0 < e ∧ e ∣ N ∧ Squarefree e)).card : ℝ))
            simpa [mul_assoc, mul_left_comm, mul_comm] using h2
        _ ≤ C * ((2:ℝ)^K * (Real.log (N:ℝ))^K) * (C2 * (Nat.floor (paramP N) : ℝ) / (Real.log (N:ℝ))^(K+1)) := by
            have h3 := mul_le_mul_of_nonneg_left hcount' (by positivity : (0:ℝ) ≤ C * ((2:ℝ)^K * (Real.log (N:ℝ))^K))
            simpa [mul_assoc, mul_left_comm, mul_comm] using h3
        _ = C * C2 * (2:ℝ)^K * (Nat.floor (paramP N) : ℝ) / Real.log (N:ℝ) := by
            have hdiv : (Real.log (N:ℝ))^K / (Real.log (N:ℝ))^(K+1) = (Real.log (N:ℝ))⁻¹ := by
              have h := Real.rpow_add hlogpos K 1
              have h' : (Real.log (N:ℝ))^(K+1) = (Real.log (N:ℝ))^K * Real.log (N:ℝ) := by
                simpa [Real.rpow_one] using h
              rw [h']
              field_simp
            rw [show C * ((2:ℝ)^K * (Real.log (N:ℝ))^K) * (C2 * (Nat.floor (paramP N) : ℝ) / (Real.log (N:ℝ))^(K+1))
                = C * C2 * (2:ℝ)^K * (Nat.floor (paramP N) : ℝ) * ((Real.log (N:ℝ))^K / (Real.log (N:ℝ))^(K+1)) by ring]
            rw [hdiv]
            ring
    have hdiv : |FejerSumR N| / (Nat.floor (paramP N) : ℝ)
        ≤ (C * C2 * (2:ℝ)^K) / Real.log (N:ℝ) := by
      rw [div_le_div_iff₀ hPpos hlogpos]
      have h := hbound
      rw [le_div_iff₀ hlogpos] at h
      exact h
    exact hdiv
  have hzero : Filter.Tendsto (fun N : ℕ => (C * C2 * (2:ℝ)^K) / Real.log (N:ℝ)) Filter.atTop (nhds 0) := by
    have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N:ℝ)) Filter.atTop Filter.atTop := by
      exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hinv : Filter.Tendsto (fun N : ℕ => (Real.log (N:ℝ))⁻¹) Filter.atTop (nhds 0) := by
      exact tendsto_inv_atTop_zero.comp hlog
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds.mul hinv : Filter.Tendsto (fun N : ℕ => (C * C2 * (2:ℝ)^K) * (Real.log (N:ℝ))⁻¹) Filter.atTop (nhds ((C * C2 * (2:ℝ)^K) * 0)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0:ℝ)) Filter.atTop (nhds 0))
    hzero
    (by filter_upwards with N; positivity : ∀ᶠ N : ℕ in Filter.atTop, (0:ℝ) ≤ |FejerSumR N| / (Nat.floor (paramP N) : ℝ))
    hb_le

lemma FejerSumR_div_paramP_o :
    Filter.Tendsto (fun N : ℕ => |FejerSumR N| / paramP N) Filter.atTop (nhds 0) := by
  have hle : ∀ᶠ N : ℕ in Filter.atTop, |FejerSumR N| / paramP N ≤ |FejerSumR N| / (Nat.floor (paramP N) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hP : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le (le_of_lt (paramP_pos N))
    have hPpos : (0:ℝ) < (Nat.floor (paramP N) : ℝ) := by
      exact_mod_cast (Nat.floor_pos.mpr (paramP_ge_one N))
    have hinv : (paramP N)⁻¹ ≤ (Nat.floor (paramP N) : ℝ)⁻¹ := by
      simpa [div_eq_mul_inv] using (one_div_le_one_div_of_le hPpos hP)
    have h := mul_le_mul_of_nonneg_left hinv (by positivity : (0:ℝ) ≤ |FejerSumR N|)
    simpa [div_eq_mul_inv] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0:ℝ)) Filter.atTop (nhds 0))
    FejerSumR_o
    (by filter_upwards with N; exact div_nonneg (by positivity : (0:ℝ) ≤ |FejerSumR N|) (le_of_lt (paramP_pos N)) : ∀ᶠ N : ℕ in Filter.atTop, (0:ℝ) ≤ |FejerSumR N| / paramP N)
    hle

lemma FejerSum_correction_o :
    Filter.Tendsto (fun N : ℕ => (paramQ N / Real.pi^2 : ℝ) * |FejerSumR N| / (N:ℝ)) Filter.atTop (nhds 0) := by
  have hmain : ∀ᶠ N : ℕ in Filter.atTop,
      (paramQ N / Real.pi^2 : ℝ) * |FejerSumR N| / (N:ℝ)
        = (1/Real.pi^2) * (|FejerSumR N| / paramP N) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (N:ℝ) ≠ 0 := by
      have h : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : (0:ℕ) < N)
      exact ne_of_gt h
    have hQ : paramQ N = (N:ℝ)/paramP N := by unfold paramQ arcScale; rfl
    rw [hQ]
    field_simp [hNpos]
  rw [tendsto_congr' hmain]
  have h := FejerSumR_div_paramP_o.const_mul (1/Real.pi^2)
  rwa [mul_zero] at h

lemma sum_sqfree_divisor_g_div_phi_le :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ g ∈ N.divisors.filter (fun g => Squarefree g ∧ g ≤ Nat.floor (paramP N)),
        (g:ℝ) / (eulerPhi g : ℝ))
      ≤ C * (Nat.floor (paramP N) : ℝ) / Real.log (N:ℝ) := by
  rcases Goldbach.FejerSum.B_le_rpow_log with ⟨K, hK, N1, h1⟩
  rcases squarefree_divisor_count_small (K+1) (by linarith : (0:ℝ) < K + 1) with ⟨C2, hC2, N2, h2⟩
  let N0 : ℕ := max N1 (max N2 3)
  refine ⟨C2, hC2, N0, ?_⟩
  intro N hN
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : 0 < N := by omega
  have hB := h1 N hN1
  have hcount := h2 N hN2
  have hlogpos : (0:ℝ) < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set P : ℕ := Nat.floor (paramP N) with hPdef
  set S : Finset ℕ := N.divisors.filter (fun g => Squarefree g ∧ g ≤ P) with hS
  have hterm : ∀ g ∈ S, (g:ℝ)/(eulerPhi g : ℝ) ≤ (Real.log (N:ℝ))^K := by
    intro g hg
    have hgmem := (Finset.mem_filter.mp hg).1
    rw [Nat.mem_divisors] at hgmem
    obtain ⟨hdvd, hNne⟩ := hgmem
    have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hdvd hNpos
    have hg1 := Goldbach.MainTermSharp.div_phi_le_B g hgpos
    have hg2 := Goldbach.MainTermSharp.B_le_B_of_dvd hgpos hdvd hNne
    exact le_trans hg1 (le_trans hg2 hB)
  have hsum_le : (∑ g ∈ S, (g:ℝ)/(eulerPhi g : ℝ)) ≤ (Real.log (N:ℝ))^K * (S.card : ℝ) := by
    calc (∑ g ∈ S, (g:ℝ)/(eulerPhi g : ℝ))
        ≤ ∑ g ∈ S, (Real.log (N:ℝ))^K := Finset.sum_le_sum hterm
      _ = (Real.log (N:ℝ))^K * (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsub : S ⊆ (Finset.range (P+1)).filter (fun g => 0 < g ∧ Squarefree g ∧ g ∣ N) := by
    intro g hg
    rw [hS, Finset.mem_filter] at hg
    obtain ⟨hgmem, hsq, hle⟩ := hg
    rw [Nat.mem_divisors] at hgmem
    obtain ⟨hdvd, hNne⟩ := hgmem
    have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hdvd hNpos
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨(by omega : g < P + 1), hgpos, hsq, hdvd⟩
  have hcard_le : (S.card : ℝ) ≤ C2 * (P:ℝ) / (Real.log (N:ℝ))^(K+1) := by
    have hcard := Finset.card_le_card hsub
    have hcardR : (S.card : ℝ) ≤ (((Finset.range (P+1)).filter (fun g => 0 < g ∧ Squarefree g ∧ g ∣ N)).card : ℝ) := by
      exact_mod_cast hcard
    exact le_trans hcardR hcount
  have hfinal : (∑ g ∈ S, (g:ℝ)/(eulerPhi g : ℝ)) ≤ C2 * (P:ℝ) / Real.log (N:ℝ) := by
    calc (∑ g ∈ S, (g:ℝ)/(eulerPhi g : ℝ))
        ≤ (Real.log (N:ℝ))^K * (S.card : ℝ) := hsum_le
      _ ≤ (Real.log (N:ℝ))^K * (C2 * (P:ℝ) / (Real.log (N:ℝ))^(K+1)) := by
          exact mul_le_mul_of_nonneg_left hcard_le (by positivity)
      _ = C2 * (P:ℝ) / Real.log (N:ℝ) := by
          field_simp
          have hpow : (Real.log (N:ℝ))^K * Real.log (N:ℝ) = (Real.log (N:ℝ))^(K+1) := by
            have h := Real.rpow_add hlogpos K 1
            simpa [Real.rpow_one] using h.symm
          nlinarith [hpow]
  simpa [hS, hPdef] using hfinal

lemma abs_ramanujan_le_phi_gcd {q N : ℕ} (hq : Squarefree q) :
    |ramanujanSum q N| ≤ (eulerPhi (Nat.gcd q N) : ℝ) := by
  rw [ramanujanSum_squarefree_holder q N hq]
  have hmu : |(moebius (q / Nat.gcd q N) : ℝ)| ≤ 1 := by
    exact_mod_cast (moebius_abs_le_one (q / Nat.gcd q N))
  have hφ : (0:ℝ) ≤ eulerPhi (Nat.gcd q N) := by
    unfold eulerPhi
    positivity
  rw [abs_mul, abs_of_nonneg hφ]
  simpa using (mul_le_mul_of_nonneg_right hmu hφ)

lemma mul_sq_div_phi_sq_le (g m : ℕ) (hg : 0 < g) :
    ((g * m : ℕ) : ℝ)^2/(eulerPhi (g*m))^2 ≤ ((g:ℝ)^2/(eulerPhi g)^2) * ((m:ℝ)^2/(eulerPhi m)^2) := by
  have h := mul_div_phi_sq_le g m hg
  calc ((g*m:ℕ):ℝ)^2/(eulerPhi (g*m))^2
      = ((g*m:ℕ):ℝ)/(eulerPhi (g*m))^2 * ((g*m:ℕ):ℝ) := by ring
    _ ≤ ((g:ℝ)/(eulerPhi g)^2 * ((m:ℝ)/(eulerPhi m)^2)) * ((g*m:ℕ):ℝ) := by
        exact mul_le_mul_of_nonneg_right h (by positivity)
    _ = ((g:ℝ)^2/(eulerPhi g)^2) * ((m:ℝ)^2/(eulerPhi m)^2) := by
        rw [show ((g*m:ℕ):ℝ) = (g:ℝ)*(m:ℝ) by push_cast; ring]
        ring_nf

/-- `φ(gcd(q,N)) ≤ Σ_{d|N, Squarefree d} φ(d)·[d|q]` (squarefree q, Gauss's theorem). -/
lemma phi_gcd_le_sum_phi_indicator (q N : ℕ) (hN : 0 < N) (hq : Squarefree q) :
    (eulerPhi (Nat.gcd q N) : ℝ) ≤ ∑ d ∈ N.divisors.filter (fun d => Squarefree d), (eulerPhi d : ℝ) * (if d ∣ q then 1 else 0) := by
  have hgcd_sq : Squarefree (Nat.gcd q N) := Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left q N) hq
  have htotient : (∑ d ∈ (Nat.gcd q N).divisors, (eulerPhi d : ℝ)) = (Nat.gcd q N : ℝ) := by
    have hsum : (∑ d ∈ (Nat.gcd q N).divisors, Nat.totient d) = Nat.gcd q N := Nat.sum_totient (Nat.gcd q N)
    have hcast : (∑ d ∈ (Nat.gcd q N).divisors, (eulerPhi d : ℝ)) = ((∑ d ∈ (Nat.gcd q N).divisors, Nat.totient d : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rfl
    rw [hcast, hsum]
  have hphi_le_gcd : (eulerPhi (Nat.gcd q N) : ℝ) ≤ (Nat.gcd q N : ℝ) := by
    exact eulerPhi_le_self (Nat.gcd q N)
  have hsub : (Nat.gcd q N).divisors ⊆ N.divisors.filter (fun d => Squarefree d ∧ d ∣ q) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨hddvd, -⟩ := hd
    have hdsq : Squarefree d := Squarefree.squarefree_of_dvd hddvd hgcd_sq
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨dvd_trans hddvd (Nat.gcd_dvd_right q N), by omega⟩, hdsq, dvd_trans hddvd (Nat.gcd_dvd_left q N)⟩
  have hle : (∑ d ∈ (Nat.gcd q N).divisors, (eulerPhi d : ℝ))
      ≤ ∑ d ∈ N.divisors.filter (fun d => Squarefree d ∧ d ∣ q), (eulerPhi d : ℝ) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro d hd hds; unfold eulerPhi; positivity)
  have hfilter : (∑ d ∈ N.divisors.filter (fun d => Squarefree d ∧ d ∣ q), (eulerPhi d : ℝ))
      = ∑ d ∈ N.divisors.filter (fun d => Squarefree d), (eulerPhi d : ℝ) * (if d ∣ q then 1 else 0) := by
    rw [Finset.sum_filter]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : d ∣ q <;> by_cases hsq : Squarefree d <;> simp [h, hsq]
  calc (eulerPhi (Nat.gcd q N) : ℝ)
      ≤ (Nat.gcd q N : ℝ) := hphi_le_gcd
    _ = (∑ d ∈ (Nat.gcd q N).divisors, (eulerPhi d : ℝ)) := htotient.symm
    _ ≤ ∑ d ∈ N.divisors.filter (fun d => Squarefree d ∧ d ∣ q), (eulerPhi d : ℝ) := hle
    _ = ∑ d ∈ N.divisors.filter (fun d => Squarefree d), (eulerPhi d : ℝ) * (if d ∣ q then 1 else 0) := hfilter

/-- Sum-of-squares bound without μ²: `Σ_{m≤X} m²/φ(m)² ≤ C·X(1+logX)²`. -/
lemma sum_sq_div_phi_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (∑ m ∈ (Finset.range (X+1)).filter (fun m => 0 < m), (m:ℝ)^2/(eulerPhi m)^2)
        ≤ C * (X:ℝ) * (1 + Real.log (X:ℝ))^2 := by
  rcases eulerPhi_quotient_log_bound with ⟨C0, hC0, hbound⟩
  refine ⟨C0^2 + 1, by positivity, ?_⟩
  intro X hX
  have hX3 : (3:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX
  have hlogX1 : (1:ℝ) ≤ Real.log (X:ℝ) := by
    have hlog3 : (1:ℝ) ≤ Real.log 3 := by
      have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
      rwa [Real.log_exp] at h
    exact le_trans hlog3 (Real.log_le_log (by norm_num) hX3)
  have hC0nn : (0:ℝ) ≤ C0 := le_of_lt hC0
  set S : Finset ℕ := (Finset.range (X+1)).filter (fun m => 0 < m) with hS
  have hfac_nonneg : (0:ℝ) ≤ (C0^2 + 1) * (1 + Real.log (X:ℝ))^2 := by positivity
  have hterm : ∀ m ∈ S, (m:ℝ)^2/(eulerPhi m)^2 ≤ (C0^2 + 1)*(1 + Real.log (X:ℝ))^2 := by
    intro m hm
    rw [hS, Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨hmlt, hmpos⟩ := hm
    have hmle : m ≤ X := by omega
    have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hmpos
    have hφpos : (0:ℝ) < eulerPhi m := by
      have h1 : 0 < eulerPhi m := by simpa [eulerPhi] using Nat.totient_pos.mpr hmpos
      exact_mod_cast h1
    rcases Nat.eq_or_lt_of_le (show 1 ≤ m from hmpos) with h1 | hgt
    · subst h1
      rw [show ((1:ℕ):ℝ) = 1 by norm_num, eulerPhi_one]
      norm_num
      have h2 : (1:ℝ) ≤ (1 + Real.log (X:ℝ))^2 := by
        nlinarith [hlogX1, sq_nonneg (1 + Real.log (X:ℝ))]
      nlinarith [h2, sq_nonneg C0]
    · have hm2 : 2 ≤ m := by omega
      have hle := hbound m hm2
      have hlogm : Real.log (m:ℝ) ≤ Real.log (X:ℝ) :=
        Real.log_le_log hmR (by exact_mod_cast hmle)
      have hle2 : (m:ℝ)/eulerPhi m ≤ C0 * Real.log (X:ℝ) :=
        le_trans hle (mul_le_mul_of_nonneg_left hlogm hC0nn)
      have hmφ1 : (0:ℝ) ≤ (m:ℝ)/eulerPhi m := div_nonneg hmR.le hφpos.le
      have hsq : ((m:ℝ)/eulerPhi m)^2 ≤ (C0*Real.log (X:ℝ))^2 := by
        have := mul_self_le_mul_self hmφ1 hle2
        simpa [pow_two] using this
      have h2 : (C0*Real.log (X:ℝ))^2 ≤ (C0^2 + 1)*(1 + Real.log (X:ℝ))^2 := by
        have heq : (C0*Real.log (X:ℝ))^2 = C0^2 * (Real.log (X:ℝ))^2 := by ring
        rw [heq]
        nlinarith [hlogX1, sq_nonneg (Real.log (X:ℝ)), sq_nonneg C0]
      have hkey : (m:ℝ)^2 / (eulerPhi m)^2 = ((m:ℝ)/eulerPhi m)^2 := by rw [div_pow]
      rw [hkey]
      exact le_trans hsq h2
  have hsum1 : (∑ m ∈ S, (m:ℝ)^2 / (eulerPhi m)^2)
      ≤ (S.card : ℝ) * ((C0^2 + 1) * (1 + Real.log (X:ℝ))^2) := by
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have hcard : (S.card : ℝ) ≤ (X:ℝ) := by
    have hsub : S ⊆ (Finset.range (X+1)).erase 0 := by
      intro m hm
      rw [hS, Finset.mem_filter, Finset.mem_range] at hm
      rw [Finset.mem_erase, Finset.mem_range]
      exact ⟨by omega, hm.1⟩
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos X)), Finset.card_range] at h4
    have : S.card ≤ X := by rw [hS]; exact h4
    exact_mod_cast this
  calc (∑ m ∈ S, (m:ℝ)^2 / (eulerPhi m)^2)
      ≤ (S.card : ℝ) * ((C0^2 + 1) * (1 + Real.log (X:ℝ))^2) := hsum1
    _ ≤ (X:ℝ) * ((C0^2 + 1) * (1 + Real.log (X:ℝ))^2) :=
        mul_le_mul_of_nonneg_right hcard hfac_nonneg
    _ = (C0^2 + 1) * (X:ℝ) * (1 + Real.log (X:ℝ))^2 := by ring

lemma sum_abs_ramanujan_sq_div_phi_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ q ∈ (Finset.range (Nat.floor (paramP N)+1)).filter (fun q => 0 < q),
        |ramanujanSum q N| * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2)
      ≤ C * (Nat.floor (paramP N) : ℝ)^2 * (1 + Real.log (Nat.floor (paramP N) : ℝ))^2 / Real.log (N:ℝ) := by
  rcases sum_sq_div_phi_sq_le with ⟨C1, hC1, h1⟩
  rcases sum_sqfree_divisor_g_div_phi_le with ⟨C2, hC2, N2, h2⟩
  let N0 : ℕ := max N2 5
  refine ⟨(C1+6) * C2, by positivity, N0, ?_⟩
  intro N hN
  have hN2 : N2 ≤ N := le_trans (le_max_left _ _) hN
  have hN5 : 5 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : 0 < N := by omega
  have houter := h2 N hN2
  have hlogpos : (0:ℝ) < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set P : ℕ := Nat.floor (paramP N) with hPdef
  have hPpos : 0 < P := by
    rw [hPdef]
    exact Nat.floor_pos.mpr (by exact_mod_cast (paramP_ge_one N))
  set A : Finset ℕ := (Finset.range (P+1)).filter (fun q => 0 < q) with hA
  have hterm1 : ∀ q ∈ A, |ramanujanSum q N| * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2
      ≤ (eulerPhi (Nat.gcd q N) : ℝ) * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2 := by
    intro q hq
    by_cases hsq : Squarefree q
    · have habs := abs_ramanujan_le_phi_gcd (N := N) hsq
      have hμ : (moebius q)^2 = 1 := (moebius_sq_eq_one_iff_squarefree q).mpr hsq
      have hnonneg : (0:ℝ) ≤ (q:ℝ)^2 / (eulerPhi q)^2 := by positivity
      calc |ramanujanSum q N| * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2
          = |ramanujanSum q N| * ((q:ℝ)^2 / (eulerPhi q)^2) := by rw [hμ]; ring
        _ ≤ (eulerPhi (Nat.gcd q N) : ℝ) * ((q:ℝ)^2 / (eulerPhi q)^2) := mul_le_mul_of_nonneg_right habs hnonneg
        _ = (eulerPhi (Nat.gcd q N) : ℝ) * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2 := by rw [hμ]; ring
    · have hμ : (moebius q)^2 = 0 := by rw [moebius_eq_zero_of_not_squarefree hsq]; ring
      rw [hμ]; simp
  have hstep1 : (∑ q ∈ A, |ramanujanSum q N| * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2)
      ≤ ∑ q ∈ A, (eulerPhi (Nat.gcd q N) : ℝ) * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2 :=
    Finset.sum_le_sum hterm1
  have hterm2 : ∀ q ∈ A, (eulerPhi (Nat.gcd q N) : ℝ) * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2
      ≤ (∑ d ∈ N.divisors.filter (fun d => Squarefree d), (eulerPhi d : ℝ) * (if d ∣ q then 1 else 0)) * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2 := by
    intro q hq
    by_cases hsq : Squarefree q
    · have h := phi_gcd_le_sum_phi_indicator q N hNpos hsq
      have hμ : (moebius q)^2 = 1 := (moebius_sq_eq_one_iff_squarefree q).mpr hsq
      have hnonneg : (0:ℝ) ≤ (q:ℝ)^2 / (eulerPhi q)^2 := by positivity
      calc (eulerPhi (Nat.gcd q N) : ℝ) * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2
          = (eulerPhi (Nat.gcd q N) : ℝ) * ((q:ℝ)^2 / (eulerPhi q)^2) := by rw [hμ]; ring
        _ ≤ (∑ d ∈ N.divisors.filter (fun d => Squarefree d), (eulerPhi d : ℝ) * (if d ∣ q then 1 else 0)) * ((q:ℝ)^2 / (eulerPhi q)^2) := mul_le_mul_of_nonneg_right h hnonneg
        _ = (∑ d ∈ N.divisors.filter (fun d => Squarefree d), (eulerPhi d : ℝ) * (if d ∣ q then 1 else 0)) * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2 := by rw [hμ]; ring
    · have hμ : (moebius q)^2 = 0 := by rw [moebius_eq_zero_of_not_squarefree hsq]; ring
      rw [hμ]; simp
  have hstep2 : (∑ q ∈ A, (eulerPhi (Nat.gcd q N) : ℝ) * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2)
      ≤ ∑ q ∈ A, (∑ d ∈ N.divisors.filter (fun d => Squarefree d), (eulerPhi d : ℝ) * (if d ∣ q then 1 else 0)) * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2 :=
    Finset.sum_le_sum hterm2
  have hstep3 : (∑ q ∈ A, (∑ d ∈ N.divisors.filter (fun d => Squarefree d), (eulerPhi d : ℝ) * (if d ∣ q then 1 else 0)) * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2)
      = ∑ d ∈ N.divisors.filter (fun d => Squarefree d), (eulerPhi d : ℝ) * (∑ q ∈ (Finset.range (P+1)).filter (fun q => d ∣ q), (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2) := by
    rw [hA]
    calc (∑ q ∈ (Finset.range (P+1)).filter (fun q => 0<q), (∑ d ∈ N.divisors.filter (fun d => Squarefree d), (eulerPhi d : ℝ) * (if d ∣ q then 1 else 0)) * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2)
        = ∑ q ∈ (Finset.range (P+1)).filter (fun q => 0<q), ∑ d ∈ N.divisors.filter (fun d => Squarefree d), ((eulerPhi d : ℝ) * (if d ∣ q then 1 else 0)) * ((moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2) := by
            apply Finset.sum_congr rfl
            intro q hq
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
            apply Finset.sum_congr rfl
            intro d hd
            ring
      _ = ∑ d ∈ N.divisors.filter (fun d => Squarefree d), ∑ q ∈ (Finset.range (P+1)).filter (fun q => 0<q), ((eulerPhi d : ℝ) * (if d ∣ q then 1 else 0)) * ((moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2) := Finset.sum_comm
      _ = ∑ d ∈ N.divisors.filter (fun d => Squarefree d), (eulerPhi d : ℝ) * (∑ q ∈ (Finset.range (P+1)).filter (fun q => d ∣ q), (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2) := by
            apply Finset.sum_congr rfl
            intro d hd
            rw [Finset.mul_sum]
            rw [Finset.sum_filter, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro q hq
            by_cases h0 : 0 < q
            · by_cases h : d ∣ q <;> simp [h, h0, mul_comm, mul_left_comm]
            · have hq0 : q = 0 := by omega
              subst hq0
              norm_num [eulerPhi, Nat.totient]
  have hstep4 : ∀ d ∈ N.divisors.filter (fun d => Squarefree d), (∑ q ∈ (Finset.range (P+1)).filter (fun q => d ∣ q), (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2)
      ≤ ((d:ℝ)^2/(eulerPhi d)^2) * (∑ m ∈ Finset.range (P / d + 1), (m:ℝ)^2/(eulerPhi m)^2) := by
    intro d hd
    have hdmem := (Finset.mem_filter.mp hd).1
    have hdvd := (Nat.mem_divisors.mp hdmem).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hNpos
    have hfil := sum_range_filter_dvd_eq P d hdpos (fun q => (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2)
    rw [hfil, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    have hμ : (moebius (d*m))^2 ≤ 1 := moebius_sq_le_one (d*m)
    have hnonneg : (0:ℝ) ≤ ((d*m:ℕ):ℝ)^2 / (eulerPhi (d*m))^2 := by positivity
    have hsq := mul_sq_div_phi_sq_le d m hdpos
    calc (moebius (d*m))^2 * ((d*m:ℕ):ℝ)^2 / (eulerPhi (d*m))^2
        = (moebius (d*m))^2 * (((d*m:ℕ):ℝ)^2 / (eulerPhi (d*m))^2) := by ring
      _ ≤ 1 * (((d*m:ℕ):ℝ)^2 / (eulerPhi (d*m))^2) := mul_le_mul_of_nonneg_right hμ hnonneg
      _ = ((d*m:ℕ):ℝ)^2 / (eulerPhi (d*m))^2 := one_mul _
      _ ≤ ((d:ℝ)^2/(eulerPhi d)^2) * ((m:ℝ)^2/(eulerPhi m)^2) := hsq
  have hfilter0 : ∀ d, (∑ m ∈ Finset.range (P / d + 1), (m:ℝ)^2/(eulerPhi m)^2)
      = ∑ m ∈ (Finset.range (P / d + 1)).filter (fun m => 0 < m), (m:ℝ)^2/(eulerPhi m)^2 := by
    intro d
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases h : 0 < m
    · simp [h]
    · have hm0 : m = 0 := by omega
      subst hm0
      norm_num [eulerPhi, Nat.totient]
  have hinner : ∀ d ∈ N.divisors.filter (fun d => Squarefree d), (∑ m ∈ Finset.range (P / d + 1), (m:ℝ)^2/(eulerPhi m)^2)
      ≤ (C1+6) * (P / d : ℕ) * (1 + Real.log (P:ℝ))^2 := by
    intro d hd
    by_cases h3 : 3 ≤ P / d
    · have hh := h1 (P / d) h3
      have hle : ((P / d : ℕ) : ℝ) ≤ (P:ℝ) := by exact_mod_cast (Nat.div_le_self P d)
      have hlog : Real.log ((P / d : ℕ) : ℝ) ≤ Real.log (P:ℝ) := by
        exact Real.log_le_log (by exact_mod_cast (by omega : 0 < P / d)) hle
      calc (∑ m ∈ Finset.range (P / d + 1), (m:ℝ)^2/(eulerPhi m)^2)
          = ∑ m ∈ (Finset.range (P / d + 1)).filter (fun m => 0 < m), (m:ℝ)^2/(eulerPhi m)^2 := hfilter0 d
        _ ≤ C1 * (P / d : ℕ) * (1 + Real.log ((P / d : ℕ) : ℝ))^2 := hh
        _ ≤ (C1+6) * (P / d : ℕ) * (1 + Real.log (P:ℝ))^2 := by
            have hC1' : (0:ℝ) ≤ C1 := le_of_lt hC1
            have hle' : C1 * (P / d : ℕ) ≤ (C1 + 6) * (P / d : ℕ) := by nlinarith [hC1]
            have hsq : (1 + Real.log ((P/d:ℕ):ℝ))^2 ≤ (1 + Real.log (P:ℝ))^2 := by
              have hlogpd : (0:ℝ) < Real.log ((P/d:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P / d))
              have h0' : (0:ℝ) ≤ 1 + Real.log ((P/d:ℕ):ℝ) := by linarith
              exact pow_le_pow_left₀ h0' (by linarith) 2
            nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ (P/d:ℕ)) hC1']
    · have hsmall : (∑ m ∈ Finset.range (P / d + 1), (m:ℝ)^2/(eulerPhi m)^2) ≤ (6:ℝ) * (P / d : ℕ) := by
        have hle2 : P / d ≤ 2 := by omega
        rcases Nat.eq_zero_or_pos (P / d) with h0 | hpos
        · rw [h0]
          norm_num [eulerPhi, Nat.totient]
        · rw [hfilter0 d]
          have hsubset : (Finset.range (P / d + 1)).filter (fun m => 0 < m) ⊆ (Finset.range 3).filter (fun m => 0 < m) := by
            intro m hm
            rw [Finset.mem_filter, Finset.mem_range] at hm ⊢
            exact ⟨by omega, hm.2⟩
          have hsubsum := Finset.sum_le_sum_of_subset_of_nonneg hsubset (by intro m hm hms; exact div_nonneg (sq_nonneg (m:ℝ)) (sq_nonneg (eulerPhi m)))
          have hle5 : (∑ m ∈ (Finset.range 3).filter (fun m => 0 < m), (m:ℝ)^2/(eulerPhi m)^2) ≤ (5:ℝ) := by
            have hφ : ∀ m ∈ (Finset.range 3).filter (fun m => 0 < m), (m:ℝ)^2/(eulerPhi m)^2 ≤ (m:ℝ)^2 := by
              intro m hm
              have hmpos : 0 < m := (Finset.mem_filter.mp hm).2
              have hφ1 : (1:ℝ) ≤ eulerPhi m := eulerPhi_ge_one m hmpos
              have hφsq : (1:ℝ) ≤ (eulerPhi m)^2 := by nlinarith [hφ1]
              have hnonneg : (0:ℝ) ≤ (m:ℝ)^2 := sq_nonneg _
              have hden : (0:ℝ) < (eulerPhi m)^2 := by positivity
              exact (div_le_iff₀ hden).mpr (by nlinarith [hφsq, hnonneg])
            have hsum : (∑ m ∈ (Finset.range 3).filter (fun m => 0 < m), (m:ℝ)^2) ≤ (5:ℝ) := by
              norm_num [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero]
            exact le_trans (Finset.sum_le_sum hφ) hsum
          have h56 : (5:ℝ) ≤ (6:ℝ) * (P / d : ℕ) := by
            have h1 : (1:ℝ) ≤ (P / d : ℕ) := by exact_mod_cast hpos
            nlinarith
          exact le_trans (le_trans hsubsum hle5) h56
      have h6 : (6:ℝ) * (P / d : ℕ) ≤ (C1+6) * (P / d : ℕ) * (1 + Real.log (P:ℝ))^2 := by
        have hlog1 : (1:ℝ) ≤ (1 + Real.log (P:ℝ))^2 := by
          have hlogP : (0:ℝ) ≤ Real.log (P:ℝ) := Real.log_nonneg (by exact_mod_cast hPpos)
          nlinarith [sq_nonneg (1 + Real.log (P:ℝ)), hlogP]
        have hpd : (0:ℝ) ≤ (P / d : ℕ) := by positivity
        have hC1_6 : (6:ℝ) ≤ C1 + 6 := by linarith [hC1]
        have hprod : (6:ℝ) * (P / d : ℕ) ≤ (C1 + 6) * (P / d : ℕ) := mul_le_mul_of_nonneg_right hC1_6 hpd
        have hprod2 : (C1 + 6) * (P / d : ℕ) ≤ (C1+6) * (P / d : ℕ) * (1 + Real.log (P:ℝ))^2 := by
          nlinarith [hlog1, hpd, hC1, sq_nonneg (1 + Real.log (P:ℝ))]
        nlinarith
      exact le_trans hsmall h6
  have hper : ∀ d ∈ N.divisors.filter (fun d => Squarefree d),
      (d:ℝ)^2/eulerPhi d * (P / d : ℕ) ≤ (P:ℝ) * ((d:ℝ)/eulerPhi d) * (if d ≤ P then 1 else 0) := by
    intro d hd
    have hdnonneg : (0:ℝ) ≤ (d:ℝ)/eulerPhi d := by unfold eulerPhi; positivity
    by_cases hle : d ≤ P
    · have hdiv : d * (P / d) ≤ P := by simpa [Nat.mul_comm] using Nat.div_mul_le_self P d
      have hdivR : ((d:ℕ):ℝ) * (P / d : ℕ) ≤ (P:ℝ) := by exact_mod_cast hdiv
      rw [if_pos hle, mul_one]
      calc (d:ℝ)^2/eulerPhi d * (P / d : ℕ)
          = (d:ℝ)/eulerPhi d * ((d:ℝ) * (P / d : ℕ)) := by ring
        _ ≤ (d:ℝ)/eulerPhi d * (P:ℝ) := mul_le_mul_of_nonneg_left hdivR hdnonneg
        _ = (P:ℝ) * ((d:ℝ)/eulerPhi d) := by ring
    · have hPdiv : P / d = 0 := Nat.div_eq_of_lt (by omega : P < d)
      rw [if_neg hle, mul_zero, hPdiv]
      norm_num
  have hfinal : (∑ q ∈ A, |ramanujanSum q N| * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2)
      ≤ (C1+6) * C2 * (P:ℝ)^2 * (1 + Real.log (P:ℝ))^2 / Real.log (N:ℝ) := by
    calc (∑ q ∈ A, |ramanujanSum q N| * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2)
        ≤ ∑ q ∈ A, (eulerPhi (Nat.gcd q N) : ℝ) * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2 := hstep1
      _ ≤ ∑ q ∈ A, (∑ d ∈ N.divisors.filter (fun d => Squarefree d), (eulerPhi d : ℝ) * (if d ∣ q then 1 else 0)) * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2 := hstep2
      _ = ∑ d ∈ N.divisors.filter (fun d => Squarefree d), (eulerPhi d : ℝ) * (∑ q ∈ (Finset.range (P+1)).filter (fun q => d ∣ q), (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2) := hstep3
      _ ≤ ∑ d ∈ N.divisors.filter (fun d => Squarefree d), (eulerPhi d : ℝ) * (((d:ℝ)^2/(eulerPhi d)^2) * (∑ m ∈ Finset.range (P / d + 1), (m:ℝ)^2/(eulerPhi m)^2)) := by
          apply Finset.sum_le_sum
          intro d hd
          exact mul_le_mul_of_nonneg_left (hstep4 d hd) (by unfold eulerPhi; positivity)
      _ ≤ ∑ d ∈ N.divisors.filter (fun d => Squarefree d), (eulerPhi d : ℝ) * (((d:ℝ)^2/(eulerPhi d)^2) * ((C1+6) * (P / d : ℕ) * (1 + Real.log (P:ℝ))^2)) := by
          apply Finset.sum_le_sum
          intro d hd
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hinner d hd) (by positivity)) (by unfold eulerPhi; positivity)
      _ = (C1+6) * (1 + Real.log (P:ℝ))^2 * (∑ d ∈ N.divisors.filter (fun d => Squarefree d), (d:ℝ)^2/eulerPhi d * (P / d : ℕ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d hd
          field_simp
      _ ≤ (C1+6) * (1 + Real.log (P:ℝ))^2 * ((P:ℝ) * (∑ d ∈ N.divisors.filter (fun d => Squarefree d ∧ d ≤ P), (d:ℝ)/eulerPhi d)) := by
          apply mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (∑ d ∈ N.divisors.filter (fun d => Squarefree d), (d:ℝ)^2/eulerPhi d * (P / d : ℕ))
              ≤ ∑ d ∈ N.divisors.filter (fun d => Squarefree d), (P:ℝ) * ((d:ℝ)/eulerPhi d) * (if d ≤ P then 1 else 0) := by
                  exact Finset.sum_le_sum hper
            _ = (P:ℝ) * (∑ d ∈ N.divisors.filter (fun d => Squarefree d ∧ d ≤ P), (d:ℝ)/eulerPhi d) := by
                  rw [Finset.mul_sum]
                  rw [Finset.sum_filter]
                  rw [Finset.sum_filter]
                  apply Finset.sum_congr rfl
                  intro d hd
                  by_cases hsq : Squarefree d <;> by_cases h : d ≤ P <;> simp [hsq, h, mul_comm, mul_left_comm]
      _ ≤ (C1+6) * (1 + Real.log (P:ℝ))^2 * ((P:ℝ) * (C2 * (P:ℝ) / Real.log (N:ℝ))) := by
          apply mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left houter (by exact_mod_cast hPpos.le)
      _ = (C1+6) * C2 * (P:ℝ)^2 * (1 + Real.log (P:ℝ))^2 / Real.log (N:ℝ) := by
          field_simp [ne_of_gt hlogpos]
  simpa [hA, hPdef] using hfinal

/-- `Σ_{q≤P} |c_q| μ(q)² q/φ(q)² ≪ P (1+log P)³ / (log N)³`. -/
lemma sum_abs_ramanujan_q_div_phi_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ q ∈ (Finset.range (Nat.floor (paramP N)+1)).filter (fun q => 0 < q),
        |ramanujanSum q N| * (moebius q)^2 * (q:ℝ) / (eulerPhi q)^2)
      ≤ C * (Nat.floor (paramP N) : ℝ) * (1 + Real.log (Nat.floor (paramP N) : ℝ))^3
          / (Real.log (N:ℝ))^3 := by
  rcases eulerPhi_quotient_log_bound with ⟨C0, hC0, hφlog⟩
  rcases sum_mul_div_phi_sq_le with ⟨Cm, hCm, hm⟩
  rcases squarefree_divisor_count_small 4 (by norm_num : (0:ℝ) < 4) with ⟨Ccard, hCcard, Ncard, hcard⟩
  let N0 : ℕ := max Ncard (max 16 (Nat.floor (Real.exp ((1:ℝ) / C0)) + 4))
  refine ⟨3 * (Cm + 1) * C0 * Ccard, by positivity, N0, ?_⟩
  intro N hN
  have hNcard : Ncard ≤ N := le_trans (le_max_left _ _) hN
  have hN16 : 16 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNpos : 0 < N := by omega
  have hlogpos : (0:ℝ) < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog1 : (1:ℝ) ≤ C0 * Real.log (N:ℝ) := by
    have hNexp : Real.exp ((1:ℝ) / C0) ≤ (N:ℝ) := by
      have hlt : Real.exp ((1:ℝ) / C0) < (Nat.floor (Real.exp ((1:ℝ) / C0)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hN0 : Nat.floor (Real.exp ((1:ℝ) / C0)) + 4 ≤ N :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
      have hcast : ((Nat.floor (Real.exp ((1:ℝ) / C0)) + 4 : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast hN0
      push_cast at hcast
      linarith [hlt]
    have hlog := Real.log_le_log (Real.exp_pos _) hNexp
    rw [Real.log_exp] at hlog
    have hC0pos : (0:ℝ) < C0 := hC0
    have hmul : (1:ℝ) ≤ C0 * Real.log (N:ℝ) := by
      have h := mul_le_mul_of_nonneg_left hlog hC0pos.le
      rw [mul_one_div, div_self hC0.ne'] at h
      exact h
    exact hmul
  set P : ℕ := Nat.floor (paramP N) with hPdef
  have hPpos : 0 < P := by
    rw [hPdef]
    exact Nat.floor_pos.mpr (by exact_mod_cast (paramP_ge_one N))
  have hPlog : (0:ℝ) ≤ Real.log (P:ℝ) := Real.log_nonneg (by exact_mod_cast hPpos)
  set A : Finset ℕ := (Finset.range (P+1)).filter (fun q => 0 < q) with hA
  let f : ℕ → ℝ := fun q => (moebius q)^2 * (q:ℝ) / (eulerPhi q)^2
  have hterm1 : ∀ q ∈ A, |ramanujanSum q N| * f q
      ≤ (eulerPhi (Nat.gcd q N) : ℝ) * f q := by
    intro q hq
    by_cases hsq : Squarefree q
    · have habs := abs_ramanujan_le_phi_gcd (N := N) hsq
      have hμ : (moebius q)^2 = 1 := (moebius_sq_eq_one_iff_squarefree q).mpr hsq
      have hnonneg : (0:ℝ) ≤ (q:ℝ) / (eulerPhi q)^2 := by positivity
      dsimp [f]
      calc |ramanujanSum q N| * ((moebius q)^2 * (q:ℝ) / (eulerPhi q)^2)
          = |ramanujanSum q N| * ((q:ℝ) / (eulerPhi q)^2) := by rw [hμ]; ring
        _ ≤ (eulerPhi (Nat.gcd q N) : ℝ) * ((q:ℝ) / (eulerPhi q)^2) :=
            mul_le_mul_of_nonneg_right habs hnonneg
        _ = (eulerPhi (Nat.gcd q N) : ℝ) * ((moebius q)^2 * (q:ℝ) / (eulerPhi q)^2) := by rw [hμ]; ring
    · have hμ : (moebius q)^2 = 0 := by rw [moebius_eq_zero_of_not_squarefree hsq]; ring
      dsimp [f]
      rw [hμ]
      simp
  have hterm2 : ∀ q ∈ A, (eulerPhi (Nat.gcd q N) : ℝ) * f q
      ≤ (∑ d ∈ N.divisors.filter (fun d => Squarefree d), (eulerPhi d : ℝ) * (if d ∣ q then 1 else 0)) * f q := by
    intro q hq
    by_cases hsq : Squarefree q
    · have h := phi_gcd_le_sum_phi_indicator q N hNpos hsq
      have hμ : (moebius q)^2 = 1 := (moebius_sq_eq_one_iff_squarefree q).mpr hsq
      have hnonneg : (0:ℝ) ≤ (q:ℝ) / (eulerPhi q)^2 := by positivity
      dsimp [f]
      calc (eulerPhi (Nat.gcd q N) : ℝ) * ((moebius q)^2 * (q:ℝ) / (eulerPhi q)^2)
          = (eulerPhi (Nat.gcd q N) : ℝ) * ((q:ℝ) / (eulerPhi q)^2) := by rw [hμ]; ring
        _ ≤ (∑ d ∈ N.divisors.filter (fun d => Squarefree d),
              (eulerPhi d : ℝ) * (if d ∣ q then 1 else 0)) * ((q:ℝ) / (eulerPhi q)^2) :=
            mul_le_mul_of_nonneg_right h hnonneg
        _ = (∑ d ∈ N.divisors.filter (fun d => Squarefree d),
              (eulerPhi d : ℝ) * (if d ∣ q then 1 else 0)) *
            ((moebius q)^2 * (q:ℝ) / (eulerPhi q)^2) := by rw [hμ]; ring
    · have hμ : (moebius q)^2 = 0 := by rw [moebius_eq_zero_of_not_squarefree hsq]; ring
      dsimp [f]
      rw [hμ]
      simp
  set D : Finset ℕ := N.divisors.filter (fun d => Squarefree d) with hD
  have hswitch : (∑ q ∈ A, (∑ d ∈ D, (eulerPhi d : ℝ) * (if d ∣ q then 1 else 0)) * f q)
      = ∑ d ∈ D, (eulerPhi d : ℝ) * (∑ q ∈ (Finset.range (P+1)).filter (fun q => d ∣ q), f q) := by
    have hmul : ∀ q ∈ A, (∑ d ∈ D, (eulerPhi d : ℝ) * (if d ∣ q then 1 else 0)) * f q
        = ∑ d ∈ D, ((eulerPhi d : ℝ) * (if d ∣ q then 1 else 0)) * f q := by
      intro q hq
      rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl hmul, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum]
    have hzero : f 0 = 0 := by
      dsimp [f]
      simp [moebius, eulerPhi, Nat.totient]
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases h0 : 0 < q
    · by_cases hdvd : d ∣ q <;> simp [h0, hdvd, mul_comm, mul_left_comm, mul_assoc]
    · have hq0 : q = 0 := by
        rw [Finset.mem_range] at hq
        omega
      subst hq0
      simp [hzero]
  have hinner : ∀ d ∈ D, (∑ q ∈ (Finset.range (P+1)).filter (fun q => d ∣ q), f q)
      ≤ ((d:ℝ) / (eulerPhi d)^2) * (3 * (Cm + 1) * (1 + Real.log (P:ℝ))^3) := by
    intro d hd
    have hdmem := (Finset.mem_filter.mp hd).1
    have hdvd := (Nat.mem_divisors.mp hdmem).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hNpos
    have hfil := sum_range_filter_dvd_eq P d hdpos f
    rw [hfil]
    have hpt : ∀ m ∈ Finset.range (P / d + 1),
        f (d * m) ≤ ((d:ℝ) / (eulerPhi d)^2) * ((m:ℝ) / (eulerPhi m)^2) := by
      intro m hm
      dsimp [f]
      have hμ : (moebius (d * m))^2 ≤ 1 := moebius_sq_le_one (d * m)
      have hsq := mul_div_phi_sq_le d m hdpos
      have hnonneg : (0:ℝ) ≤ ((d * m : ℕ) : ℝ) / (eulerPhi (d * m))^2 := by positivity
      calc (moebius (d * m))^2 * ((d * m : ℕ) : ℝ) / (eulerPhi (d * m))^2
          = (moebius (d * m))^2 * (((d * m : ℕ) : ℝ) / (eulerPhi (d * m))^2) := by ring
        _ ≤ 1 * (((d * m : ℕ) : ℝ) / (eulerPhi (d * m))^2) := mul_le_mul_of_nonneg_right hμ hnonneg
        _ = ((d * m : ℕ) : ℝ) / (eulerPhi (d * m))^2 := by ring
        _ ≤ ((d:ℝ) / (eulerPhi d)^2) * ((m:ℝ) / (eulerPhi m)^2) := hsq
    have hsumle := Finset.sum_le_sum hpt
    have hfac : (∑ m ∈ Finset.range (P / d + 1),
          ((d:ℝ) / (eulerPhi d)^2) * ((m:ℝ) / (eulerPhi m)^2))
        = ((d:ℝ) / (eulerPhi d)^2) * (∑ m ∈ Finset.range (P / d + 1), (m:ℝ) / (eulerPhi m)^2) := by
      rw [Finset.mul_sum]
    rw [hfac] at hsumle
    have htail : (∑ m ∈ Finset.range (P / d + 1), (m:ℝ) / (eulerPhi m)^2)
        ≤ 3 * (Cm + 1) * (1 + Real.log (P:ℝ))^3 := by
      have hfilter : (∑ m ∈ Finset.range (P / d + 1), (m:ℝ) / (eulerPhi m)^2)
          = ∑ m ∈ (Finset.range (P / d + 1)).filter (fun m => 0 < m), (m:ℝ) / (eulerPhi m)^2 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m hm
        by_cases hm0 : 0 < m
        · simp [hm0]
        · have : m = 0 := by
            rw [Finset.mem_range] at hm
            omega
          subst this
          simp [eulerPhi, Nat.totient]
      rw [hfilter]
      by_cases h3 : 3 ≤ P / d
      · have hh := hm (P / d) h3
        have hle : ((P / d : ℕ) : ℝ) ≤ (P:ℝ) := by exact_mod_cast (Nat.div_le_self P d)
        have hlog : Real.log ((P / d : ℕ) : ℝ) ≤ Real.log (P:ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < P / d)) hle
        have hpow : (1 + Real.log ((P / d : ℕ) : ℝ))^3 ≤ (1 + Real.log (P:ℝ))^3 := by
          have h0 : (0:ℝ) ≤ 1 + Real.log ((P / d : ℕ) : ℝ) := by
            have : (0:ℝ) < Real.log ((P / d : ℕ) : ℝ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < P / d))
            linarith
          exact pow_le_pow_left₀ h0 (by linarith) 3
        have hsmall : Cm * (1 + Real.log ((P / d : ℕ) : ℝ))^3
            ≤ 3 * (Cm + 1) * (1 + Real.log (P:ℝ))^3 := by
          have hCm0 : (0:ℝ) ≤ Cm := hCm.le
          have h1 : Cm ≤ 3 * (Cm + 1) := by nlinarith
          have hbase : (0:ℝ) ≤ (1 + Real.log (P:ℝ))^3 := by positivity
          nlinarith [hpow, mul_nonneg hCm0 (by positivity : (0:ℝ) ≤ (1 + Real.log ((P / d : ℕ) : ℝ))^3)]
        exact le_trans hh hsmall
      · have hle2 : P / d ≤ 2 := by omega
        have hsubset : (Finset.range (P / d + 1)).filter (fun m => 0 < m)
            ⊆ (Finset.range 3).filter (fun m => 0 < m) := by
          intro m hm
          rw [Finset.mem_filter, Finset.mem_range] at hm ⊢
          exact ⟨by omega, hm.2⟩
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg hsubset
          (by intro m hm hms; exact div_nonneg (Nat.cast_nonneg m) (sq_nonneg (eulerPhi m)))
        have h5 : (∑ m ∈ (Finset.range 3).filter (fun m => 0 < m), (m:ℝ) / (eulerPhi m)^2) ≤ 3 := by
          have hφ : ∀ m ∈ (Finset.range 3).filter (fun m => 0 < m),
              (m:ℝ) / (eulerPhi m)^2 ≤ (m:ℝ) := by
            intro m hm
            have hmpos : 0 < m := (Finset.mem_filter.mp hm).2
            have hφ1 : (1:ℝ) ≤ eulerPhi m := eulerPhi_ge_one m hmpos
            have hden : (0:ℝ) < (eulerPhi m)^2 := by positivity
            have hsq : (1:ℝ) ≤ (eulerPhi m)^2 := by nlinarith [hφ1]
            exact (div_le_iff₀ hden).mpr (by nlinarith [hsq])
          have hsum : (∑ m ∈ (Finset.range 3).filter (fun m => 0 < m), (m:ℝ)) ≤ 3 := by
            norm_num [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero]
          exact le_trans (Finset.sum_le_sum hφ) hsum
        have hroom : (3:ℝ) ≤ 3 * (Cm + 1) * (1 + Real.log (P:ℝ))^3 := by
          have hbase : (1:ℝ) ≤ (1 + Real.log (P:ℝ))^3 := by
            have h0 : (1:ℝ) ≤ 1 + Real.log (P:ℝ) := by linarith
            nlinarith [hPlog, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h0 3]
          have hCm1 : (1:ℝ) ≤ Cm + 1 := by linarith [hCm]
          nlinarith [hbase, hCm1]
        exact le_trans (le_trans hsub h5) hroom
    exact le_trans hsumle (mul_le_mul_of_nonneg_left htail (by positivity))
  have hdiv : ∀ d ∈ D, (d:ℝ) / eulerPhi d ≤ C0 * Real.log (N:ℝ) := by
    intro d hd
    have hdmem := (Finset.mem_filter.mp hd).1
    have hdvd := (Nat.mem_divisors.mp hdmem).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hNpos
    rcases Nat.eq_or_lt_of_le (show 1 ≤ d from hdpos) with h1 | hgt
    · subst h1
      rw [eulerPhi_one]
      simpa using hlog1
    · have hd2 : 2 ≤ d := by omega
      have hle := hφlog d hd2
      have hdleN : (d:ℝ) ≤ (N:ℝ) := by exact_mod_cast (Nat.le_of_dvd hNpos hdvd)
      have hlogd : Real.log (d:ℝ) ≤ Real.log (N:ℝ) :=
        Real.log_le_log (by exact_mod_cast hdpos) hdleN
      exact le_trans hle (mul_le_mul_of_nonneg_left hlogd hC0.le)
  have hcount := hcard N hNcard
  have hcardle : (((D.filter (fun d => d ≤ P)).card : ℝ))
      ≤ Ccard * (P:ℝ) / (Real.log (N:ℝ))^4 := by
    have hsub : D.filter (fun d => d ≤ P)
        ⊆ (Finset.range (P+1)).filter (fun g => 0 < g ∧ Squarefree g ∧ g ∣ N) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      obtain ⟨hdD, hdle⟩ := hd
      rw [hD, Finset.mem_filter] at hdD
      obtain ⟨hdmem, hsq⟩ := hdD
      rw [Nat.mem_divisors] at hdmem
      obtain ⟨hdvd, -⟩ := hdmem
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, Nat.pos_of_dvd_of_pos hdvd hNpos, hsq, hdvd⟩
    have hcardsub := Finset.card_le_card hsub
    have hcardR : ((D.filter (fun d => d ≤ P)).card : ℝ)
        ≤ (((Finset.range (P+1)).filter (fun g => 0 < g ∧ Squarefree g ∧ g ∣ N)).card : ℝ) := by
      exact_mod_cast hcardsub
    simpa [hPdef] using le_trans hcardR hcount
  have houter : (∑ d ∈ D, (d:ℝ) / eulerPhi d * (if d ≤ P then 1 else 0))
      ≤ C0 * Real.log (N:ℝ) * (Ccard * (P:ℝ) / (Real.log (N:ℝ))^4) := by
    calc (∑ d ∈ D, (d:ℝ) / eulerPhi d * (if d ≤ P then 1 else 0))
        = ∑ d ∈ D.filter (fun d => d ≤ P), (d:ℝ) / eulerPhi d := by
            rw [Finset.sum_filter (s := D) (p := fun d => d ≤ P)
              (f := fun d => (d : ℝ) / eulerPhi d)]
            apply Finset.sum_congr rfl
            intro d hd
            by_cases h : d ≤ P <;> simp [h]
      _ ≤ ∑ d ∈ D.filter (fun d => d ≤ P), C0 * Real.log (N:ℝ) := by
            apply Finset.sum_le_sum
            intro d hd
            exact hdiv d (Finset.mem_of_mem_filter d hd)
      _ = C0 * Real.log (N:ℝ) * ((D.filter (fun d => d ≤ P)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ C0 * Real.log (N:ℝ) * (Ccard * (P:ℝ) / (Real.log (N:ℝ))^4) :=
            mul_le_mul_of_nonneg_left hcardle (by positivity)
  -- The `d > P` contribution vanishes because `P / d = 0`, so only `m = 0` occurs and `f 0 = 0`.
  have hvanish : ∀ d ∈ D, P < d →
      (∑ q ∈ (Finset.range (P+1)).filter (fun q => d ∣ q), f q) = 0 := by
    intro d hd hdgt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 hNpos
    have hfil := sum_range_filter_dvd_eq P d hdpos f
    have hdiv0 : P / d = 0 := Nat.div_eq_of_lt hdgt
    rw [hfil, hdiv0]
    dsimp [f]
    simp [moebius, eulerPhi, Nat.totient]
  have hfinal : (∑ q ∈ A, |ramanujanSum q N| * f q)
      ≤ 3 * (Cm + 1) * C0 * Ccard * (P:ℝ) * (1 + Real.log (P:ℝ))^3 / (Real.log (N:ℝ))^3 := by
    calc (∑ q ∈ A, |ramanujanSum q N| * f q)
        ≤ ∑ q ∈ A, (eulerPhi (Nat.gcd q N) : ℝ) * f q := Finset.sum_le_sum hterm1
      _ ≤ ∑ q ∈ A, (∑ d ∈ D, (eulerPhi d : ℝ) * (if d ∣ q then 1 else 0)) * f q :=
          Finset.sum_le_sum hterm2
      _ = ∑ d ∈ D, (eulerPhi d : ℝ) * (∑ q ∈ (Finset.range (P+1)).filter (fun q => d ∣ q), f q) := hswitch
      _ ≤ ∑ d ∈ D, (if d ≤ P then
            (eulerPhi d : ℝ) * (((d:ℝ) / (eulerPhi d)^2) * (3 * (Cm + 1) * (1 + Real.log (P:ℝ))^3))
            else 0) := by
          apply Finset.sum_le_sum
          intro d hd
          by_cases hdle : d ≤ P
          · rw [if_pos hdle]
            exact mul_le_mul_of_nonneg_left (hinner d hd) (by unfold eulerPhi; positivity)
          · rw [if_neg hdle, hvanish d hd (by omega : P < d)]
            simp
      _ = (3 * (Cm + 1) * (1 + Real.log (P:ℝ))^3) *
            (∑ d ∈ D, (d:ℝ) / eulerPhi d * (if d ≤ P then 1 else 0)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d hd
          by_cases hdle : d ≤ P
          · simp only [if_pos hdle]
            have hφpos : (0:ℝ) < eulerPhi d := by
              have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 hNpos
              exact_mod_cast (eulerPhi_pos d hdpos)
            calc (eulerPhi d : ℝ) * (((d : ℝ) / (eulerPhi d) ^ 2) * (3 * (Cm + 1) * (1 + Real.log (P : ℝ)) ^ 3))
                = ((eulerPhi d : ℝ) * ((d : ℝ) / (eulerPhi d) ^ 2)) * (3 * (Cm + 1) * (1 + Real.log (P : ℝ)) ^ 3) := by ring
              _ = ((d : ℝ) / eulerPhi d) * (3 * (Cm + 1) * (1 + Real.log (P : ℝ)) ^ 3) := by
                  congr 1
                  field_simp [hφpos.ne']
              _ = (3 * (Cm + 1) * (1 + Real.log (P : ℝ)) ^ 3) * (((d : ℝ) / eulerPhi d) * 1) := by ring
          · simp only [if_neg hdle, mul_zero]
      _ ≤ (3 * (Cm + 1) * (1 + Real.log (P:ℝ))^3) *
            (C0 * Real.log (N:ℝ) * (Ccard * (P:ℝ) / (Real.log (N:ℝ))^4)) :=
          mul_le_mul_of_nonneg_left houter (by positivity)
      _ = 3 * (Cm + 1) * C0 * Ccard * (P:ℝ) * (1 + Real.log (P:ℝ))^3 / (Real.log (N:ℝ))^3 := by
          field_simp [ne_of_gt hlogpos]
  have hflat : (∑ q ∈ A, |ramanujanSum q N| * (moebius q)^2 * (q:ℝ) / (eulerPhi q)^2)
      = ∑ q ∈ A, |ramanujanSum q N| * f q := by
    apply Finset.sum_congr rfl
    intro q hq
    simp [f]
    ring
  simpa [hA, hPdef] using hflat.trans_le hfinal

/-- `Σ c_q (μ/φ)² (K_q − N) = o(N)`, so the kernel defect is `o(N/L²)`. -/
lemma kernelDefect_o :
    Tendsto (fun N : ℕ =>
        ‖_root_.Goldbach.VminMajor.kernelDefect N‖ / ((N : ℝ) / (logN N) ^ 2))
      atTop (nhds 0) := by
  rcases sum_abs_ramanujan_q_div_phi_sq_le with ⟨C, hC, N0, hsum⟩
  set s1 : ℕ → ℝ := fun N =>
    ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      |ramanujanSum q N| * (moebius q) ^ 2 * (q : ℝ) / (eulerPhi q) ^ 2
  set s2 : ℕ → ℝ := fun N =>
    ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      |ramanujanSum q N| * (moebius q) ^ 2 / (eulerPhi q) ^ 2
  have hs2le : ∀ N : ℕ, s2 N ≤ s1 N := by
    intro N
    apply Finset.sum_le_sum
    intro q hq
    have hqpos : 0 < q := (Finset.mem_filter.mp hq).2
    have hφ : (0 : ℝ) < eulerPhi q := eulerPhi_pos q hqpos
    rw [div_le_div_iff_of_pos_right (pow_pos hφ 2)]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (Nat.succ_le_of_lt hqpos))
  have hpiece1 : Tendsto (fun N : ℕ =>
      (2 / Real.pi ^ 2) * C * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
        / (Real.log (N : ℝ)) ^ 2) atTop (nhds 0) := by
    have hle : ∀ᶠ N : ℕ in atTop,
        (2 / Real.pi ^ 2) * C * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
          / (Real.log (N : ℝ)) ^ 2
          ≤ (16 * C / Real.pi ^ 2) * (Real.log (N : ℝ)) ^ (-(5 / 4) : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 3] with N hN
      have hLpos : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
        have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
          have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
          rwa [Real.log_exp] at h
        exact le_trans hlog3 (Real.log_le_log (by norm_num : (0 : ℝ) < 3)
          (by exact_mod_cast (by omega : 3 ≤ N)))
      have hP : (Nat.floor (paramP N) : ℝ) ≤ paramP N :=
        Nat.floor_le (by linarith [paramP_ge_one N])
      have hPpos : (0 : ℝ) < (Nat.floor (paramP N) : ℝ) := by
        exact_mod_cast (Nat.floor_pos.mpr (by exact_mod_cast (paramP_ge_one N)))
      have hlogP : Real.log (Nat.floor (paramP N) : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
        calc Real.log (Nat.floor (paramP N) : ℝ)
            ≤ Real.log (paramP N) := Real.log_le_log hPpos hP
          _ = (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
              rw [show paramP N = Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) from rfl, Real.log_exp]
      have hL14 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow hL1 (by norm_num)
      have hsumlog : 1 + Real.log (Nat.floor (paramP N) : ℝ)
          ≤ 2 * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by linarith
      have hnn : (0 : ℝ) ≤ 1 + Real.log (Nat.floor (paramP N) : ℝ) := by positivity
      have hcube0 : (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
          ≤ (2 * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) ^ 3 := pow_le_pow_left₀ hnn hsumlog 3
      have hcube' : (2 * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) ^ 3
          = 8 * (Real.log (N : ℝ)) ^ (3 / 4 : ℝ) := by
        have h3 : ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) ^ 3
            = (Real.log (N : ℝ)) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
          norm_num
        calc (2 * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) ^ 3
            = 8 * ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) ^ 3 := by ring
          _ = 8 * (Real.log (N : ℝ)) ^ (3 / 4 : ℝ) := by rw [h3]
      have hcube : (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
          ≤ 8 * (Real.log (N : ℝ)) ^ (3 / 4 : ℝ) := le_trans hcube0 (le_of_eq hcube')
      have hsqpow : (Real.log (N : ℝ)) ^ 2 = (Real.log (N : ℝ)) ^ (2 : ℝ) :=
        (Real.rpow_natCast (Real.log (N : ℝ)) 2).symm
      have hdiv : (Real.log (N : ℝ)) ^ (3 / 4 : ℝ) / (Real.log (N : ℝ)) ^ (2 : ℝ)
          = (Real.log (N : ℝ)) ^ (-(5 / 4) : ℝ) := by
        rw [← Real.rpow_sub hLpos]
        norm_num
      have hcoeff : (0 : ℝ) ≤ (2 / Real.pi ^ 2) * C := by positivity
      have hmul := mul_le_mul_of_nonneg_left hcube hcoeff
      calc (2 / Real.pi ^ 2) * C * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
            / (Real.log (N : ℝ)) ^ 2
          ≤ (2 / Real.pi ^ 2) * C * (8 * (Real.log (N : ℝ)) ^ (3 / 4 : ℝ))
            / (Real.log (N : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right hmul (sq_nonneg _)
          _ = (16 * C / Real.pi ^ 2) * (Real.log (N : ℝ)) ^ (-(5 / 4) : ℝ) := by
            calc (2 / Real.pi ^ 2) * C * (8 * (Real.log (N : ℝ)) ^ (3 / 4 : ℝ))
                  / (Real.log (N : ℝ)) ^ 2
                = (16 * C / Real.pi ^ 2) * ((Real.log (N : ℝ)) ^ (3 / 4 : ℝ)
                  / (Real.log (N : ℝ)) ^ 2) := by ring
              _ = (16 * C / Real.pi ^ 2) * ((Real.log (N : ℝ)) ^ (3 / 4 : ℝ)
                  / (Real.log (N : ℝ)) ^ (2 : ℝ)) := by rw [hsqpow]
              _ = (16 * C / Real.pi ^ 2) * (Real.log (N : ℝ)) ^ (-(5 / 4) : ℝ) := by rw [hdiv]
    have htend : Tendsto (fun N : ℕ =>
        (16 * C / Real.pi ^ 2) * (Real.log (N : ℝ)) ^ (-(5 / 4) : ℝ)) atTop (nhds 0) := by
      convert ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (5 / 4 : ℝ))).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul
          (16 * C / Real.pi ^ 2) using 2 <;> norm_num
    have hnn : ∀ᶠ N : ℕ in atTop, (0 : ℝ) ≤
        (2 / Real.pi ^ 2) * C * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
          / (Real.log (N : ℝ)) ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop 3] with N hN
      positivity
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend hnn hle
  have hpiece2 : Tendsto (fun N : ℕ =>
      (2 * Real.log (N : ℝ) + 2) * C * (Nat.floor (paramP N) : ℝ)
        * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
        / ((N : ℝ) * (Real.log (N : ℝ)) ^ 3)) atTop (nhds 0) := by
    have hle : ∀ᶠ N : ℕ in atTop,
        (2 * Real.log (N : ℝ) + 2) * C * (Nat.floor (paramP N) : ℝ)
          * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
          / ((N : ℝ) * (Real.log (N : ℝ)) ^ 3)
          ≤ 32 * C * (N : ℝ) ^ (-(1 / 2) : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 16))] with N hN
      have hNcast : Real.exp 16 ≤ (N : ℝ) := by
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
      have hL16 : (16 : ℝ) ≤ Real.log (N : ℝ) := by
        rw [← Real.log_exp (x := 16)]
        exact Real.log_le_log (Real.exp_pos _) hNcast
      have hLpos : (0 : ℝ) < Real.log (N : ℝ) := lt_of_lt_of_le (by norm_num) hL16
      have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
      have hP : (Nat.floor (paramP N) : ℝ) ≤ paramP N :=
        Nat.floor_le (by linarith [paramP_ge_one N])
      have hPpos : (0 : ℝ) < (Nat.floor (paramP N) : ℝ) := by
        exact_mod_cast (Nat.floor_pos.mpr (by exact_mod_cast (paramP_ge_one N)))
      have hlogP : Real.log (Nat.floor (paramP N) : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
        calc Real.log (Nat.floor (paramP N) : ℝ)
            ≤ Real.log (paramP N) := Real.log_le_log hPpos hP
          _ = (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
              rw [show paramP N = Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) from rfl, Real.log_exp]
      have hL14 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow hL1 (by norm_num)
      have hsumlog : 1 + Real.log (Nat.floor (paramP N) : ℝ)
          ≤ 2 * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by linarith
      have hcube : (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
          ≤ 8 * (Real.log (N : ℝ)) ^ (3 / 4 : ℝ) := by
        have hnn : (0 : ℝ) ≤ 1 + Real.log (Nat.floor (paramP N) : ℝ) := by positivity
        have hpow := pow_le_pow_left₀ hnn hsumlog 3
        have h8 : (2 * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) ^ 3
            = 8 * (Real.log (N : ℝ)) ^ (3 / 4 : ℝ) := by
          rw [mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
          norm_num
        linarith
      have hL34 : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (3 / 4 : ℝ) := by
        have h16 : (16 : ℝ) ^ (3 / 4 : ℝ) ≤ (Real.log (N : ℝ)) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hL16 (by norm_num)
        have h16v : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
          rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have hhalf : (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.log (N : ℝ) / 2 := by
        have hmul : (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (3 / 4 : ℝ)
            = Real.log (N : ℝ) := by
          rw [← Real.rpow_add hLpos]
          norm_num
        have hge : (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) * 2
            ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hL34 (Real.rpow_nonneg hLpos.le _)
        linarith
      have hNpos : (0 : ℝ) < (N : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (Nat.ceil_pos.mpr (Real.exp_pos _)) hN)
      have hden : (0 : ℝ) < (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by positivity
      have hnum : (2 * Real.log (N : ℝ) + 2) * C * (Nat.floor (paramP N) : ℝ)
          * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
          ≤ 32 * C * Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))
            * (Real.log (N : ℝ)) ^ (7 / 4 : ℝ) := by
        have hlin : 2 * Real.log (N : ℝ) + 2 ≤ 4 * Real.log (N : ℝ) := by linarith
        have hPexp : paramP N = Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := rfl
        have h74 : Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (3 / 4 : ℝ)
            = (Real.log (N : ℝ)) ^ (7 / 4 : ℝ) := by
          nth_rw 1 [show Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ (1 : ℝ) from (Real.rpow_one _).symm]
          rw [← Real.rpow_add hLpos]
          norm_num
        have hstep1 : (2 * Real.log (N : ℝ) + 2) * C * (Nat.floor (paramP N) : ℝ)
            * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
            ≤ (4 * Real.log (N : ℝ)) * C * (Nat.floor (paramP N) : ℝ)
              * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3 := by
          have hnn : (0 : ℝ) ≤ C * (Nat.floor (paramP N) : ℝ)
              * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3 := by positivity
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right hlin hnn
        have hstep2 : (4 * Real.log (N : ℝ)) * C * (Nat.floor (paramP N) : ℝ)
            * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
            ≤ (4 * Real.log (N : ℝ)) * C * paramP N
              * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3 := by
          have hnn : (0 : ℝ) ≤ (4 * Real.log (N : ℝ)) * C
              * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3 := by positivity
          have hmul := mul_le_mul_of_nonneg_right hP hnn
          simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
        have hstep3 : (4 * Real.log (N : ℝ)) * C * paramP N
            * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
            ≤ (4 * Real.log (N : ℝ)) * C * paramP N
              * (8 * (Real.log (N : ℝ)) ^ (3 / 4 : ℝ)) := by
          have hnn : (0 : ℝ) ≤ (4 * Real.log (N : ℝ)) * C * paramP N := by
            exact mul_nonneg (mul_nonneg (by linarith) hC.le)
              (le_trans (by norm_num : (0 : ℝ) ≤ 1) (paramP_ge_one N))
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left hcube hnn
        calc (2 * Real.log (N : ℝ) + 2) * C * (Nat.floor (paramP N) : ℝ)
              * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
            ≤ (4 * Real.log (N : ℝ)) * C * paramP N
              * (8 * (Real.log (N : ℝ)) ^ (3 / 4 : ℝ)) := le_trans (le_trans hstep1 hstep2) hstep3
          _ = 32 * C * Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))
              * (Real.log (N : ℝ)) ^ (7 / 4 : ℝ) := by
              rw [hPexp]
              calc (4 * Real.log (N : ℝ)) * C * Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))
                    * (8 * (Real.log (N : ℝ)) ^ (3 / 4 : ℝ))
                  = 32 * C * Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))
                    * (Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (3 / 4 : ℝ)) := by ring
                _ = 32 * C * Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))
                    * (Real.log (N : ℝ)) ^ (7 / 4 : ℝ) := by rw [h74]
      have hpow : (Real.log (N : ℝ)) ^ (7 / 4 : ℝ) / (Real.log (N : ℝ)) ^ (3 : ℝ)
          = 1 / (Real.log (N : ℝ)) ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_sub hLpos, one_div, ← Real.rpow_neg hLpos.le]
        norm_num
      have hsq3 : (Real.log (N : ℝ)) ^ 3 = (Real.log (N : ℝ)) ^ (3 : ℝ) :=
        (Real.rpow_natCast (Real.log (N : ℝ)) 3).symm
      have hinv : 1 / (Real.log (N : ℝ)) ^ (5 / 4 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < (Real.log (N : ℝ)) ^ (5 / 4 : ℝ))]
        exact Real.one_le_rpow hL1 (by norm_num)
      have hexp : Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) - Real.log (N : ℝ))
          ≤ Real.exp (-(Real.log (N : ℝ)) / 2) := by
        apply Real.exp_le_exp.mpr
        linarith
      have hexp' : Real.exp (-(Real.log (N : ℝ)) / 2) = (N : ℝ) ^ (-(1 / 2) : ℝ) := by
        rw [Real.rpow_def_of_pos hNpos]
        congr 1
        ring
      calc (2 * Real.log (N : ℝ) + 2) * C * (Nat.floor (paramP N) : ℝ)
            * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
            / ((N : ℝ) * (Real.log (N : ℝ)) ^ 3)
          ≤ 32 * C * Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))
              * (Real.log (N : ℝ)) ^ (7 / 4 : ℝ)
              / ((N : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
              exact div_le_div_of_nonneg_right hnum hden.le
          _ = 32 * C * Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) - Real.log (N : ℝ))
              * (1 / (Real.log (N : ℝ)) ^ (5 / 4 : ℝ)) := by
              have hdenEq : (N : ℝ) * (Real.log (N : ℝ)) ^ 3
                  = Real.exp (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ (3 : ℝ) := by
                nth_rw 1 [(Real.exp_log hNpos).symm]
                rw [hsq3]
              calc 32 * C * Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))
                    * (Real.log (N : ℝ)) ^ (7 / 4 : ℝ)
                    / ((N : ℝ) * (Real.log (N : ℝ)) ^ 3)
                  = 32 * C * Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))
                    * (Real.log (N : ℝ)) ^ (7 / 4 : ℝ)
                    / (Real.exp (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ (3 : ℝ)) := by
                      rw [hdenEq]
                _ = 32 * C * (Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))
                    / Real.exp (Real.log (N : ℝ)))
                    * ((Real.log (N : ℝ)) ^ (7 / 4 : ℝ) / (Real.log (N : ℝ)) ^ (3 : ℝ)) := by ring
                _ = 32 * C * Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) - Real.log (N : ℝ))
                    * (1 / (Real.log (N : ℝ)) ^ (5 / 4 : ℝ)) := by
                      rw [← Real.exp_sub, hpow]
          _ ≤ 32 * C * (N : ℝ) ^ (-(1 / 2) : ℝ) := by
              have hexp'' : Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) - Real.log (N : ℝ))
                  ≤ (N : ℝ) ^ (-(1 / 2) : ℝ) := le_trans hexp (le_of_eq hexp')
              have hscaled := mul_le_mul_of_nonneg_left hexp'' (by positivity : (0 : ℝ) ≤ 32 * C)
              have hsmall := mul_le_mul_of_nonneg_right hscaled
                (by positivity : (0 : ℝ) ≤ 1 / (Real.log (N : ℝ)) ^ (5 / 4 : ℝ))
              have hone := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 32 * C * (N : ℝ) ^ (-(1 / 2) : ℝ))
              calc 32 * C * Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) - Real.log (N : ℝ))
                    * (1 / (Real.log (N : ℝ)) ^ (5 / 4 : ℝ))
                  ≤ 32 * C * (N : ℝ) ^ (-(1 / 2) : ℝ) * (1 / (Real.log (N : ℝ)) ^ (5 / 4 : ℝ)) := by
                      simpa [mul_assoc] using hsmall
                _ ≤ 32 * C * (N : ℝ) ^ (-(1 / 2) : ℝ) * 1 := by
                      simpa [mul_assoc] using hone
                _ = 32 * C * (N : ℝ) ^ (-(1 / 2) : ℝ) := by ring
    have htend : Tendsto (fun N : ℕ => 32 * C * (N : ℝ) ^ (-(1 / 2) : ℝ)) atTop (nhds 0) := by
      convert ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))).comp
        tendsto_natCast_atTop_atTop).const_mul (32 * C) using 2 <;> norm_num
    have hnn : ∀ᶠ N : ℕ in atTop, (0 : ℝ) ≤
        (2 * Real.log (N : ℝ) + 2) * C * (Nat.floor (paramP N) : ℝ)
          * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
          / ((N : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
      filter_upwards [Filter.eventually_ge_atTop 3] with N hN
      positivity
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend hnn hle
  have hle : ∀ᶠ N : ℕ in atTop,
      ‖_root_.Goldbach.VminMajor.kernelDefect N‖ / ((N : ℝ) / (logN N) ^ 2)
        ≤ (2 / Real.pi ^ 2) * C * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
            / (Real.log (N : ℝ)) ^ 2
          + (2 * Real.log (N : ℝ) + 2) * C * (Nat.floor (paramP N) : ℝ)
            * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
            / ((N : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
    filter_upwards [Filter.eventually_ge_atTop (max N0 3)] with N hN
    have hN0 : N0 ≤ N := le_trans (le_max_left _ _) hN
    have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
    have hLpos : (0 : ℝ) < logN N := by
      unfold logN
      exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hden : (0 : ℝ) < (N : ℝ) / (logN N) ^ 2 := by positivity
    have hratio := _root_.Goldbach.VminMajor.kernelDefect_ratio_le N hN3
    have hs1le := hsum N hN0
    have hlogle : Real.log ((N : ℝ) / 2) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (div_le_self (by positivity) (by norm_num))
    have hPpos : (0 : ℝ) < paramP N := lt_of_lt_of_le (by norm_num) (paramP_ge_one N)
    have hPf : (Nat.floor (paramP N) : ℝ) / paramP N ≤ 1 := by
      rw [div_le_one hPpos]
      exact Nat.floor_le (by linarith [paramP_ge_one N])
    have hlogid : logN N = Real.log (N : ℝ) := rfl
    have hfirst : (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) / paramP N * s1 N
        ≤ (2 / Real.pi ^ 2) * C * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
          / (Real.log (N : ℝ)) ^ 2 := by
      have hlognn : (0 : ℝ) ≤ Real.log ((N : ℝ) / 2) :=
        Real.log_nonneg (by
          have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
          linarith)
      have hα : (0 : ℝ) ≤ (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) / paramP N := by
        positivity
      have hbound : s1 N ≤ C * (Nat.floor (paramP N) : ℝ)
          * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3 / (Real.log (N : ℝ)) ^ 3 := by
        simpa [s1, hlogid] using hs1le
      have hstep := mul_le_mul_of_nonneg_left hbound hα
      have hfac : (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) / paramP N
          * (C * (Nat.floor (paramP N) : ℝ)
            * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3 / (Real.log (N : ℝ)) ^ 3)
          = (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * ((Nat.floor (paramP N) : ℝ) / paramP N)
            * C * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3 / (Real.log (N : ℝ)) ^ 3 := by
        ring
      have hdrop : (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * ((Nat.floor (paramP N) : ℝ) / paramP N)
          * C * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3 / (Real.log (N : ℝ)) ^ 3
          ≤ (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * C
            * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3 / (Real.log (N : ℝ)) ^ 3 := by
        have hnn : (0 : ℝ) ≤ (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * C
            * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3 / (Real.log (N : ℝ)) ^ 3 := by
          positivity
        have hmul := mul_le_mul_of_nonneg_right hPf hnn
        calc (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * ((Nat.floor (paramP N) : ℝ) / paramP N)
              * C * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3 / (Real.log (N : ℝ)) ^ 3
            = ((Nat.floor (paramP N) : ℝ) / paramP N) *
              ((2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * C
                * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3 / (Real.log (N : ℝ)) ^ 3) := by ring
          _ ≤ 1 * ((2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * C
                * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3 / (Real.log (N : ℝ)) ^ 3) := hmul
          _ = (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * C
              * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3 / (Real.log (N : ℝ)) ^ 3 := by ring
      have hlogdrop : (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * C
          * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3 / (Real.log (N : ℝ)) ^ 3
          ≤ (2 / Real.pi ^ 2) * C * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
            / (Real.log (N : ℝ)) ^ 2 := by
        set cube : ℝ := (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
        set L : ℝ := Real.log (N : ℝ)
        have hLne : L ≠ 0 := ne_of_gt hLpos
        have hcoeff : (0 : ℝ) ≤ (2 / Real.pi ^ 2) * C * cube / L ^ 3 := by
          unfold cube L
          positivity
        have hmul := mul_le_mul_of_nonneg_left hlogle hcoeff
        have hleft : (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * C * cube / L ^ 3
            = (2 / Real.pi ^ 2) * C * cube / L ^ 3 * Real.log ((N : ℝ) / 2) := by ring
        have hright : (2 / Real.pi ^ 2) * C * cube / L ^ 3 * L
            = (2 / Real.pi ^ 2) * C * cube / L ^ 2 := by
          field_simp [hLne]
        rw [hleft]
        exact le_trans hmul (le_of_eq hright)
      linarith [hstep]
    have hsecond : (2 * Real.log (N : ℝ) + 2) / (N : ℝ) * s2 N
        ≤ (2 * Real.log (N : ℝ) + 2) * C * (Nat.floor (paramP N) : ℝ)
          * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
          / ((N : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
      have hβ : (0 : ℝ) ≤ (2 * Real.log (N : ℝ) + 2) / (N : ℝ) := by positivity
      have hchain : s2 N ≤ C * (Nat.floor (paramP N) : ℝ)
          * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3 / (Real.log (N : ℝ)) ^ 3 :=
        le_trans (hs2le N) (by simpa [s1, hlogid] using hs1le)
      have hstep := mul_le_mul_of_nonneg_left hchain hβ
      have hfac : (2 * Real.log (N : ℝ) + 2) / (N : ℝ)
          * (C * (Nat.floor (paramP N) : ℝ)
            * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3 / (Real.log (N : ℝ)) ^ 3)
          = (2 * Real.log (N : ℝ) + 2) * C * (Nat.floor (paramP N) : ℝ)
            * (1 + Real.log (Nat.floor (paramP N) : ℝ)) ^ 3
            / ((N : ℝ) * (Real.log (N : ℝ)) ^ 3) := by ring
      linarith
    have hratio' : ‖_root_.Goldbach.VminMajor.kernelDefect N‖ / ((N : ℝ) / (logN N) ^ 2)
        ≤ (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) / paramP N * s1 N
          + (2 * Real.log (N : ℝ) + 2) / (N : ℝ) * s2 N := by
      simpa [s1, s2, hlogid] using hratio
    linarith
  have hnn : ∀ᶠ N : ℕ in atTop,
      (0 : ℝ) ≤ ‖_root_.Goldbach.VminMajor.kernelDefect N‖ / ((N : ℝ) / (logN N) ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    positivity
  have hadd := hpiece1.add hpiece2
  rw [zero_add] at hadd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hadd hnn hle

lemma tendsto_one_add_logP_sq_div_logN :
    Tendsto (fun N : ℕ => (1 + Real.log (Nat.floor (paramP N) : ℝ))^2 / Real.log (N:ℝ)) atTop (nhds 0) := by
  have hle : ∀ᶠ N : ℕ in atTop,
      (1 + Real.log (Nat.floor (paramP N) : ℝ))^2 / Real.log (N:ℝ)
        ≤ 4 * (Real.log (N:ℝ))^(-1/2:ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hN1 : (1:ℕ) ≤ N := by omega
    have hL1 : (1:ℝ) ≤ Real.log (N:ℝ) := by
      have hlog3 : (1:ℝ) ≤ Real.log 3 := by
        have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
        rwa [Real.log_exp] at h
      exact le_trans hlog3 (Real.log_le_log (by norm_num : (0:ℝ) < 3) (by exact_mod_cast (by omega : 3 ≤ N) : (3:ℝ) ≤ (N:ℝ)))
    have hLpos : (0:ℝ) < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hP : (Nat.floor (paramP N) : ℝ) ≤ paramP N := by
      exact_mod_cast (Nat.floor_le (by linarith [paramP_ge_one N]))
    have hPpos : (0:ℝ) < (Nat.floor (paramP N) : ℝ) := by
      exact_mod_cast (Nat.floor_pos.mpr (by exact_mod_cast (paramP_ge_one N)))
    have hlogP : Real.log (Nat.floor (paramP N) : ℝ) ≤ Real.log (paramP N) := Real.log_le_log hPpos hP
    have hlogPexp : Real.log (paramP N) = (Real.log (N:ℝ))^(1/4:ℝ) := by
      rw [show paramP N = Real.exp ((Real.log (N:ℝ))^(1/4:ℝ)) from rfl, Real.log_exp]
    have hlogPle : Real.log (Nat.floor (paramP N) : ℝ) ≤ (Real.log (N:ℝ))^(1/4:ℝ) := by
      calc Real.log (Nat.floor (paramP N) : ℝ) ≤ Real.log (paramP N) := hlogP
        _ = (Real.log (N:ℝ))^(1/4:ℝ) := hlogPexp
    have hL14ge1 : (1:ℝ) ≤ (Real.log (N:ℝ))^(1/4:ℝ) := Real.one_le_rpow hL1 (by norm_num : (0:ℝ) ≤ 1/4)
    have hL14nn : (0:ℝ) ≤ (Real.log (N:ℝ))^(1/4:ℝ) := le_trans (by norm_num : (0:ℝ) ≤ 1) hL14ge1
    have hL14le : (Real.log (N:ℝ))^(1/4:ℝ) ≤ (Real.log (N:ℝ))^(1/2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1/4:ℝ) ≤ 1/2)
    have hL12ge1 : (1:ℝ) ≤ (Real.log (N:ℝ))^(1/2:ℝ) := Real.one_le_rpow hL1 (by norm_num : (0:ℝ) ≤ 1/2)
    have hsq : (1 + Real.log (Nat.floor (paramP N) : ℝ))^2 ≤ 4 * (Real.log (N:ℝ))^(1/2:ℝ) := by
      have h0 : (0:ℝ) ≤ 1 + Real.log (Nat.floor (paramP N) : ℝ) := by positivity
      have hle2 : 1 + Real.log (Nat.floor (paramP N) : ℝ) ≤ 1 + (Real.log (N:ℝ))^(1/4:ℝ) := by linarith
      have hsq1 : (1 + Real.log (Nat.floor (paramP N) : ℝ))^2 ≤ (1 + (Real.log (N:ℝ))^(1/4:ℝ))^2 :=
        pow_le_pow_left₀ h0 hle2 2
      have ha2 : (Real.log (N:ℝ))^(1/4:ℝ) * (Real.log (N:ℝ))^(1/4:ℝ) = (Real.log (N:ℝ))^(1/2:ℝ) := by
        have h := Real.rpow_add hLpos (1/4) (1/4)
        rw [← h]
        norm_num
      have hsq2 : (1 + (Real.log (N:ℝ))^(1/4:ℝ))^2 ≤ 4 * (Real.log (N:ℝ))^(1/2:ℝ) := by
        nlinarith [hL12ge1, hL14le, hL14nn, ha2]
      exact le_trans hsq1 hsq2
    have hpow : (Real.log (N:ℝ))^(1/2:ℝ) / Real.log (N:ℝ) = (Real.log (N:ℝ))^(-1/2:ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      have h := Real.rpow_add hLpos (1/2) (-1)
      rw [← h]
      norm_num
    calc (1 + Real.log (Nat.floor (paramP N) : ℝ))^2 / Real.log (N:ℝ)
        ≤ 4 * (Real.log (N:ℝ))^(1/2:ℝ) / Real.log (N:ℝ) := div_le_div_of_nonneg_right hsq (le_of_lt hLpos)
      _ = 4 * (Real.log (N:ℝ))^(-1/2:ℝ) := by rw [mul_div_assoc, hpow]
  have htend4 : Tendsto (fun N : ℕ => 4 * (Real.log (N:ℝ))^(-1/2:ℝ)) atTop (nhds 0) := by
    convert ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 4 using 2 <;> norm_num
  have hnn : ∀ᶠ N : ℕ in atTop, (0:ℝ) ≤ (1 + Real.log (Nat.floor (paramP N) : ℝ))^2 / Real.log (N:ℝ) := by
    filter_upwards with N
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend4 hnn hle

/-- The third sharp-error term `= o(N)`: `Σ|c_q|μ²q²/φ²·(q²Q²/(π³N)) = o(N)`. -/
lemma sharp_error_o :
    Tendsto (fun N : ℕ =>
      (∑ q ∈ (Finset.range (Nat.floor (paramP N)+1)).filter (fun q => 0 < q),
        |ramanujanSum q N| * ((moebius q)^2 / (eulerPhi q)^2)
          * (((q:ℝ)^2 * (paramQ N)^2) / (Real.pi^3 * (N:ℝ)))) / (N:ℝ)) atTop (nhds 0) := by
  rcases sum_abs_ramanujan_sq_div_phi_sq_le with ⟨C, hC, N0, hC⟩
  have hle : ∀ᶠ N : ℕ in atTop,
      (∑ q ∈ (Finset.range (Nat.floor (paramP N)+1)).filter (fun q => 0 < q),
        |ramanujanSum q N| * ((moebius q)^2 / (eulerPhi q)^2)
          * (((q:ℝ)^2 * (paramQ N)^2) / (Real.pi^3 * (N:ℝ)))) / (N:ℝ)
        ≤ (4 * C / Real.pi^3) * (Real.log (N:ℝ))^(-1/2:ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop N0, Filter.eventually_ge_atTop 3] with N hN hN3
    have hN1 : (1:ℕ) ≤ N := by omega
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hsum := hC N hN
    have hQ : paramQ N = (N:ℝ) / paramP N := by unfold paramQ arcScale; rfl
    have hPpos : (0:ℝ) < paramP N := paramP_pos N
    have hL1 : (1:ℝ) ≤ Real.log (N:ℝ) := by
      have hlog3 : (1:ℝ) ≤ Real.log 3 := by
        have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
        rwa [Real.log_exp] at h
      exact le_trans hlog3 (Real.log_le_log (by norm_num : (0:ℝ) < 3) (by exact_mod_cast (by omega : 3 ≤ N) : (3:ℝ) ≤ (N:ℝ)))
    have hLpos : (0:ℝ) < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hP : (Nat.floor (paramP N) : ℝ) ≤ paramP N := by
      exact_mod_cast (Nat.floor_le (by linarith [paramP_ge_one N]))
    have hPpos' : (0:ℝ) < (Nat.floor (paramP N) : ℝ) := by
      exact_mod_cast (Nat.floor_pos.mpr (by exact_mod_cast (paramP_ge_one N)))
    have hlogP : Real.log (Nat.floor (paramP N) : ℝ) ≤ Real.log (paramP N) := Real.log_le_log hPpos' hP
    have hlogPexp : Real.log (paramP N) = (Real.log (N:ℝ))^(1/4:ℝ) := by
      rw [show paramP N = Real.exp ((Real.log (N:ℝ))^(1/4:ℝ)) from rfl, Real.log_exp]
    have hlogPle : Real.log (Nat.floor (paramP N) : ℝ) ≤ (Real.log (N:ℝ))^(1/4:ℝ) := by
      calc Real.log (Nat.floor (paramP N) : ℝ) ≤ Real.log (paramP N) := hlogP
        _ = (Real.log (N:ℝ))^(1/4:ℝ) := hlogPexp
    have hL14ge1 : (1:ℝ) ≤ (Real.log (N:ℝ))^(1/4:ℝ) := Real.one_le_rpow hL1 (by norm_num : (0:ℝ) ≤ 1/4)
    have hL14nn : (0:ℝ) ≤ (Real.log (N:ℝ))^(1/4:ℝ) := le_trans (by norm_num : (0:ℝ) ≤ 1) hL14ge1
    have hL14le : (Real.log (N:ℝ))^(1/4:ℝ) ≤ (Real.log (N:ℝ))^(1/2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1/4:ℝ) ≤ 1/2)
    have hL12ge1 : (1:ℝ) ≤ (Real.log (N:ℝ))^(1/2:ℝ) := Real.one_le_rpow hL1 (by norm_num : (0:ℝ) ≤ 1/2)
    have hsq : (1 + Real.log (Nat.floor (paramP N) : ℝ))^2 ≤ 4 * (Real.log (N:ℝ))^(1/2:ℝ) := by
      have h0 : (0:ℝ) ≤ 1 + Real.log (Nat.floor (paramP N) : ℝ) := by positivity
      have hle2 : 1 + Real.log (Nat.floor (paramP N) : ℝ) ≤ 1 + (Real.log (N:ℝ))^(1/4:ℝ) := by linarith
      have hsq1 : (1 + Real.log (Nat.floor (paramP N) : ℝ))^2 ≤ (1 + (Real.log (N:ℝ))^(1/4:ℝ))^2 :=
        pow_le_pow_left₀ h0 hle2 2
      have ha2 : (Real.log (N:ℝ))^(1/4:ℝ) * (Real.log (N:ℝ))^(1/4:ℝ) = (Real.log (N:ℝ))^(1/2:ℝ) := by
        have h := Real.rpow_add hLpos (1/4) (1/4)
        rw [← h]
        norm_num
      have hsq2 : (1 + (Real.log (N:ℝ))^(1/4:ℝ))^2 ≤ 4 * (Real.log (N:ℝ))^(1/2:ℝ) := by
        nlinarith [hL12ge1, hL14le, hL14nn, ha2]
      exact le_trans hsq1 hsq2
    have hpow : (Real.log (N:ℝ))^(1/2:ℝ) / Real.log (N:ℝ) = (Real.log (N:ℝ))^(-1/2:ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      have h := Real.rpow_add hLpos (1/2) (-1)
      rw [← h]
      norm_num
    have hratio : (paramQ N)^2 / (N:ℝ)^2 * (Nat.floor (paramP N) : ℝ)^2 ≤ 1 := by
      rw [hQ]
      have hnonneg : (0:ℝ) ≤ (Nat.floor (paramP N) : ℝ) := by exact_mod_cast (Nat.zero_le _)
      have hratio1 : (Nat.floor (paramP N) : ℝ)/paramP N ≤ 1 := (div_le_iff₀ hPpos).mpr (by simpa using hP)
      have hratio1nn : (0:ℝ) ≤ (Nat.floor (paramP N) : ℝ)/paramP N := div_nonneg hnonneg (le_of_lt hPpos)
      calc (paramQ N)^2 / (N:ℝ)^2 * (Nat.floor (paramP N) : ℝ)^2
          = ((Nat.floor (paramP N) : ℝ)/paramP N)^2 := by
            rw [hQ]
            field_simp [ne_of_gt hNpos, ne_of_gt hPpos]
        _ ≤ 1 := by nlinarith [hratio1nn, hratio1]
    calc (∑ q ∈ (Finset.range (Nat.floor (paramP N)+1)).filter (fun q => 0 < q),
        |ramanujanSum q N| * ((moebius q)^2 / (eulerPhi q)^2) * (((q:ℝ)^2 * (paramQ N)^2) / (Real.pi^3 * (N:ℝ)))) / (N:ℝ)
        = (paramQ N)^2 / (Real.pi^3 * (N:ℝ)^2) * (∑ q ∈ (Finset.range (Nat.floor (paramP N)+1)).filter (fun q => 0 < q),
            |ramanujanSum q N| * (moebius q)^2 * (q:ℝ)^2 / (eulerPhi q)^2) := by
            rw [Finset.sum_div]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro q hq
            field_simp [ne_of_gt hNpos]
      _ ≤ (paramQ N)^2 / (Real.pi^3 * (N:ℝ)^2) * (C * (Nat.floor (paramP N) : ℝ)^2 * (1 + Real.log (Nat.floor (paramP N) : ℝ))^2 / Real.log (N:ℝ)) := by
            apply mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (C / Real.pi^3) * ((1 + Real.log (Nat.floor (paramP N) : ℝ))^2 / Real.log (N:ℝ)) := by
            rw [hQ]
            calc (paramQ N)^2 / (Real.pi^3 * (N:ℝ)^2) * (C * (Nat.floor (paramP N) : ℝ)^2 * (1 + Real.log (Nat.floor (paramP N) : ℝ))^2 / Real.log (N:ℝ))
                = (C / Real.pi^3) * (((paramQ N)^2 / (N:ℝ)^2 * (Nat.floor (paramP N) : ℝ)^2) * ((1 + Real.log (Nat.floor (paramP N) : ℝ))^2 / Real.log (N:ℝ))) := by
                    field_simp [ne_of_gt hNpos, ne_of_gt hPpos]
              _ ≤ (C / Real.pi^3) * ((1 + Real.log (Nat.floor (paramP N) : ℝ))^2 / Real.log (N:ℝ)) := by
                    apply mul_le_mul_of_nonneg_left ?_ (by positivity)
                    exact mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (le_of_lt hLpos)) hratio
      _ ≤ (4 * C / Real.pi^3) * (Real.log (N:ℝ))^(-1/2:ℝ) := by
            have hbound : (1 + Real.log (Nat.floor (paramP N) : ℝ))^2 / Real.log (N:ℝ) ≤ 4 * (Real.log (N:ℝ))^(-1/2:ℝ) := by
              have hdiv : (1 + Real.log (Nat.floor (paramP N) : ℝ))^2 / Real.log (N:ℝ) ≤ 4 * (Real.log (N:ℝ))^(1/2:ℝ) / Real.log (N:ℝ) := div_le_div_of_nonneg_right hsq (le_of_lt hLpos)
              have hpow4 : 4 * (Real.log (N:ℝ))^(1/2:ℝ) / Real.log (N:ℝ) = 4 * (Real.log (N:ℝ))^(-1/2:ℝ) := by
                rw [mul_div_assoc, hpow]
              exact le_trans hdiv (le_of_eq hpow4)
            calc C / Real.pi^3 * ((1 + Real.log (Nat.floor (paramP N) : ℝ))^2 / Real.log (N:ℝ))
                ≤ C / Real.pi^3 * (4 * (Real.log (N:ℝ))^(-1/2:ℝ)) := mul_le_mul_of_nonneg_left hbound (by positivity)
              _ = (4 * C / Real.pi^3) * (Real.log (N:ℝ))^(-1/2:ℝ) := by ring
  have hnn : ∀ᶠ N : ℕ in atTop, (0:ℝ) ≤
      (∑ q ∈ (Finset.range (Nat.floor (paramP N)+1)).filter (fun q => 0 < q),
        |ramanujanSum q N| * ((moebius q)^2 / (eulerPhi q)^2) * (((q:ℝ)^2 * (paramQ N)^2) / (Real.pi^3 * (N:ℝ)))) / (N:ℝ) := by
    filter_upwards with N
    positivity
  have htend : Tendsto (fun N : ℕ => (4 * C / Real.pi^3) * (Real.log (N:ℝ))^(-1/2:ℝ)) atTop (nhds 0) := by
    convert ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (4 * C / Real.pi^3) using 2 <;> norm_num
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend hnn hle

lemma sum_Ico_telescope' (f : ℕ → ℝ) (m : ℕ) :
    ∀ n, m ≤ n → (∑ i ∈ Finset.Ico m n, (f i - f (i + 1))) = f m - f n := by
  intro n
  induction n with
  | zero => intro h; rw [Nat.eq_zero_of_le_zero h]; simp
  | succ k ih =>
      intro h
      rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
      · have hmk' : m ≤ k := by omega
        rw [Finset.sum_Ico_succ_top hmk', ih hmk']
        ring
      · have hme : m = k + 1 := by omega
        subst hme
        simp

/-- shift:`Σ_{m∈Icc(X+1) Y} f m = Σ_{i∈Ico X Y} f(i+1)`. -/
lemma sum_Icc_eq_sum_Ico_succ (f : ℕ → ℝ) (X Y : ℕ) (hXY : X ≤ Y) :
    (∑ m ∈ Finset.Icc (X+1) Y, f m) = ∑ i ∈ Finset.Ico X Y, f (i+1) := by
  have hIcc : Finset.Icc (X+1) Y = Finset.Ico (X+1) (Y+1) := by
    ext m; simp [Finset.mem_Icc, Finset.mem_Ico]
  rw [hIcc, Finset.sum_Ico_eq_sum_range f (X+1) (Y+1),
      Finset.sum_Ico_eq_sum_range (fun i => f (i+1)) X Y]
  rw [show (Y+1) - (X+1) = Y - X by omega]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  omega

/-- `Σ_{m∈Icc(X+1) Y} 1/m² ≤ 1/X`. -/
lemma sum_Icc_inv_sq_le_inv (X Y : ℕ) (hX : 1 ≤ X) (hXY : X ≤ Y) :
    (∑ m ∈ Finset.Icc (X+1) Y, 1/(m:ℝ)^2) ≤ 1/(X:ℝ) := by
  rw [sum_Icc_eq_sum_Ico_succ (fun m => 1/(m:ℝ)^2) X Y hXY]
  have hterm : ∀ i ∈ Finset.Ico X Y, 1/((i+1:ℕ):ℝ)^2 ≤ 1/((i:ℝ) * ((i+1:ℕ):ℝ)) := by
    intro i hi
    have hi_pos : 0 < i := by rw [Finset.mem_Ico] at hi; omega
    have hipos : (0:ℝ) < ((i+1:ℕ):ℝ) := by positivity
    have hipos' : (0:ℝ) < (i:ℝ) := by exact_mod_cast hi_pos
    have hden : (0:ℝ) < (i:ℝ) * ((i+1:ℕ):ℝ) := mul_pos hipos' hipos
    have hle : (i:ℝ) * ((i+1:ℕ):ℝ) ≤ ((i+1:ℕ):ℝ)^2 := by
      have hle' : (i:ℝ) ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast (by omega : i ≤ i + 1)
      have hnn : (0:ℝ) ≤ ((i+1:ℕ):ℝ) := le_of_lt hipos
      nlinarith
    exact one_div_le_one_div_of_le hden hle
  have hrewrite : ∀ i ∈ Finset.Ico X Y, 1/((i:ℝ) * ((i+1:ℕ):ℝ)) = 1/(i:ℝ) - 1/((i+1:ℕ):ℝ) := by
    intro i hi
    have hi_pos : 0 < i := by rw [Finset.mem_Ico] at hi; omega
    have hipos : (i:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hi_pos)
    have hipos' : ((i+1:ℕ):ℝ) ≠ 0 := ne_of_gt (by positivity)
    have h := inv_sub_inv hipos hipos'
    have hsub : ((i+1:ℕ):ℝ) - (i:ℝ) = 1 := by
      rw [Nat.cast_succ]
      ring
    rw [hsub] at h
    simpa [one_div] using h.symm
  calc (∑ i ∈ Finset.Ico X Y, 1/((i+1:ℕ):ℝ)^2)
      ≤ ∑ i ∈ Finset.Ico X Y, 1/((i:ℝ) * ((i+1:ℕ):ℝ)) := Finset.sum_le_sum hterm
    _ = ∑ i ∈ Finset.Ico X Y, (1/(i:ℝ) - 1/((i+1:ℕ):ℝ)) := by
        exact Finset.sum_congr rfl (by intro i hi; exact hrewrite i hi)
    _ = 1/(X:ℝ) - 1/(Y:ℝ) := by
        simpa [one_div] using (sum_Ico_telescope' (fun i : ℕ => (i:ℝ)⁻¹) X Y hXY)
    _ ≤ 1/(X:ℝ) := by
        have hYpos : (0:ℝ) < (Y:ℝ) := by exact_mod_cast (by omega : 0 < Y)
        have hnonneg : (0:ℝ) ≤ 1/(Y:ℝ) := by positivity
        linarith

/-- `Σ_{m∈Icc(X²+1) Y} 1/m^{3/2} ≤ 2/X`. -/
lemma sum_Icc_inv_pow_three_half_le (X Y : ℕ) (hX : 1 ≤ X) (hXY : X*X ≤ Y) :
    (∑ m ∈ Finset.Icc (X*X+1) Y, 1/(m:ℝ)^(3/2:ℝ)) ≤ 2/(X:ℝ) := by
  rw [sum_Icc_eq_sum_Ico_succ (fun m => 1/(m:ℝ)^(3/2:ℝ)) (X*X) Y hXY]
  have hterm : ∀ i ∈ Finset.Ico (X*X) Y, 1/((i+1:ℕ):ℝ)^(3/2:ℝ) ≤ 2 * (1/(i:ℝ)^(1/2:ℝ) - 1/((i+1:ℕ):ℝ)^(1/2:ℝ)) := by
    intro i hi
    have hXsq : 1 ≤ X*X := by nlinarith [hX]
    have hi1 : 1 ≤ i := by rw [Finset.mem_Ico] at hi; exact le_trans hXsq hi.1
    have h := rpow_neg_half_telescope i hi1
    rw [Real.rpow_neg (by positivity) (3/2), Real.rpow_neg (by positivity) (1/2), Real.rpow_neg (by positivity) (1/2)] at h
    simpa [one_div] using h
  have htelescope : (∑ i ∈ Finset.Ico (X*X) Y, 2 * (1/(i:ℝ)^(1/2:ℝ) - 1/((i+1:ℕ):ℝ)^(1/2:ℝ))) ≤ 2/(X:ℝ) := by
    rw [← Finset.mul_sum]
    have htel : (∑ i ∈ Finset.Ico (X*X) Y, (1/(i:ℝ)^(1/2:ℝ) - 1/((i+1:ℕ):ℝ)^(1/2:ℝ))) = 1/(((X*X:ℕ):ℝ)^(1/2:ℝ)) - 1/((Y:ℕ):ℝ)^(1/2:ℝ) := by
      exact sum_Ico_telescope' (fun i : ℕ => 1/(i:ℝ)^(1/2:ℝ)) (X*X) Y hXY
    rw [htel]
    have hXsq : 1/(((X*X:ℕ):ℝ)^(1/2:ℝ)) = 1/(X:ℝ) := by
      have hsq : ((X*X:ℕ):ℝ) = (X:ℝ)^2 := by
        rw [Nat.cast_mul]
        ring
      rw [hsq]
      have hXpos' : (0:ℝ) ≤ (X:ℝ) := by exact_mod_cast (le_of_lt (by omega : 0 < X))
      rw [← Real.sqrt_eq_rpow]
      rw [Real.sqrt_sq hXpos']
    rw [hXsq]
    have hY : (0:ℝ) ≤ 1/((Y:ℕ):ℝ)^(1/2:ℝ) := by positivity
    have hsub : 1/(X:ℝ) - 1/((Y:ℕ):ℝ)^(1/2:ℝ) ≤ 1/(X:ℝ) := by linarith
    calc 2 * (1/(X:ℝ) - 1/((Y:ℕ):ℝ)^(1/2:ℝ))
        ≤ 2 * (1/(X:ℝ)) := mul_le_mul_of_nonneg_left hsub (by norm_num : (0:ℝ) ≤ 2)
      _ = 2/(X:ℝ) := by ring
  exact le_trans (Finset.sum_le_sum hterm) htelescope

/-- `(log m)² ≤ 16·√m`. -/
lemma log_sq_le_sixteen_sqrt (m : ℕ) : (Real.log (m:ℝ))^2 ≤ 16 * Real.sqrt (m:ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0; norm_num [Real.log_zero]
  · have hmpos : (0:ℝ) < (m:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm0)
    have hrpow : (0:ℝ) < (m:ℝ)^(1/4:ℝ) := Real.rpow_pos_of_pos hmpos _
    have h1 : Real.log ((m:ℝ)^(1/4:ℝ)) ≤ (m:ℝ)^(1/4:ℝ) - 1 := Real.log_le_sub_one_of_pos hrpow
    have h2 : Real.log ((m:ℝ)^(1/4:ℝ)) = (1/4:ℝ) * Real.log (m:ℝ) := Real.log_rpow hmpos (1/4)
    have h4 : Real.log (m:ℝ) ≤ 4 * (m:ℝ)^(1/4:ℝ) := by
      rw [h2] at h1
      nlinarith
    have hlog_nonneg : (0:ℝ) ≤ Real.log (m:ℝ) := by
      exact Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm0)))
    have hsq : (Real.log (m:ℝ))^2 ≤ (4 * (m:ℝ)^(1/4:ℝ))^2 := pow_le_pow_left₀ hlog_nonneg h4 2
    have hsq2 : (4 * (m:ℝ)^(1/4:ℝ))^2 = 16 * Real.sqrt (m:ℝ) := by
      rw [show (4 * (m:ℝ)^(1/4:ℝ))^2 = 16 * ((m:ℝ)^(1/4:ℝ))^2 by ring]
      have hsq' : ((m:ℝ)^(1/4:ℝ))^2 = (m:ℝ)^(1/2:ℝ) := by
        rw [sq]
        rw [← Real.rpow_add hmpos (1/4) (1/4)]
        norm_num
      rw [hsq', Real.sqrt_eq_rpow]
    rw [hsq2] at hsq
    exact hsq

/-- Tail bound `Σ_{m∈Icc(X+1) Y} (log m)²/m² ≤ 50·(log X)²/X`. -/
lemma sum_tail_log_sq_div_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ Y : ℕ, X ≤ Y →
      (∑ m ∈ Finset.Icc (X+1) Y, (Real.log (m:ℝ))^2/(m:ℝ)^2) ≤ C * (Real.log (X:ℝ))^2/(X:ℝ) := by
  refine ⟨50, by norm_num, 3, ?_⟩
  intro X hX Y hXY
  have hX3 : (3:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX
  have hlogX1 : (1:ℝ) ≤ Real.log (X:ℝ) := by
    have hlog3 : (1:ℝ) ≤ Real.log 3 := by
      have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
      rwa [Real.log_exp] at h
    exact le_trans hlog3 (Real.log_le_log (by norm_num) hX3)
  have hXpos : (0:ℝ) < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  by_cases hXYsq : X*X ≤ Y
  · have hsmall : (∑ m ∈ Finset.Icc (X+1) (X*X), (Real.log (m:ℝ))^2/(m:ℝ)^2) ≤ 4 * (Real.log (X:ℝ))^2/(X:ℝ) := by
      have hlogm : ∀ m ∈ Finset.Icc (X+1) (X*X), Real.log (m:ℝ) ≤ 2 * Real.log (X:ℝ) := by
        intro m hm
        have hmle : m ≤ X*X := (Finset.mem_Icc.mp hm).2
        have hmge : X+1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmpos : (0:ℝ) < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hmR : (m:ℝ) ≤ (X:ℝ)^2 := by
          calc (m:ℝ) ≤ ((X*X:ℕ):ℝ) := by exact_mod_cast hmle
            _ = (X:ℝ)^2 := by rw [Nat.cast_mul]; ring
        have hlogm' : Real.log (m:ℝ) ≤ Real.log ((X:ℝ)^2) := Real.log_le_log hmpos hmR
        have hlogX2 : Real.log ((X:ℝ)^2) = 2 * Real.log (X:ℝ) := by
          simpa using (Real.log_pow (X:ℝ) 2)
        linarith
      have hterm : ∀ m ∈ Finset.Icc (X+1) (X*X), (Real.log (m:ℝ))^2/(m:ℝ)^2 ≤ 4 * (Real.log (X:ℝ))^2 * (1/(m:ℝ)^2) := by
        intro m hm
        have hmge : X+1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hlm := hlogm m hm
        have h0 : (0:ℝ) ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
        have hsq : (Real.log (m:ℝ))^2 ≤ (2 * Real.log (X:ℝ))^2 := pow_le_pow_left₀ h0 hlm 2
        have hsq2 : (2 * Real.log (X:ℝ))^2 = 4 * (Real.log (X:ℝ))^2 := by ring
        calc (Real.log (m:ℝ))^2/(m:ℝ)^2
            = (Real.log (m:ℝ))^2 * (1/(m:ℝ)^2) := by ring
          _ ≤ 4 * (Real.log (X:ℝ))^2 * (1/(m:ℝ)^2) := by
              rw [hsq2] at hsq
              exact mul_le_mul_of_nonneg_right hsq (by positivity)
      have hsum : (∑ m ∈ Finset.Icc (X+1) (X*X), (Real.log (m:ℝ))^2/(m:ℝ)^2)
          ≤ 4 * (Real.log (X:ℝ))^2 * (∑ m ∈ Finset.Icc (X+1) (X*X), 1/(m:ℝ)^2) := by
        calc (∑ m ∈ Finset.Icc (X+1) (X*X), (Real.log (m:ℝ))^2/(m:ℝ)^2)
            ≤ ∑ m ∈ Finset.Icc (X+1) (X*X), 4 * (Real.log (X:ℝ))^2 * (1/(m:ℝ)^2) := Finset.sum_le_sum hterm
          _ = 4 * (Real.log (X:ℝ))^2 * (∑ m ∈ Finset.Icc (X+1) (X*X), 1/(m:ℝ)^2) := by rw [Finset.mul_sum]
      have htail : (∑ m ∈ Finset.Icc (X+1) (X*X), 1/(m:ℝ)^2) ≤ 1/(X:ℝ) := sum_Icc_inv_sq_le_inv X (X*X) (by omega : 1 ≤ X) (by nlinarith [hX])
      calc (∑ m ∈ Finset.Icc (X+1) (X*X), (Real.log (m:ℝ))^2/(m:ℝ)^2)
          ≤ 4 * (Real.log (X:ℝ))^2 * (∑ m ∈ Finset.Icc (X+1) (X*X), 1/(m:ℝ)^2) := hsum
        _ ≤ 4 * (Real.log (X:ℝ))^2 * (1/(X:ℝ)) := mul_le_mul_of_nonneg_left htail (by positivity)
        _ = 4 * (Real.log (X:ℝ))^2/(X:ℝ) := by ring
    have hlarge : (∑ m ∈ Finset.Icc (X*X+1) Y, (Real.log (m:ℝ))^2/(m:ℝ)^2) ≤ 32/(X:ℝ) := by
      have hterm : ∀ m ∈ Finset.Icc (X*X+1) Y, (Real.log (m:ℝ))^2/(m:ℝ)^2 ≤ 16/(m:ℝ)^(3/2:ℝ) := by
        intro m hm
        have hmge : X*X+1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmpos : (0:ℝ) < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hlog := log_sq_le_sixteen_sqrt m
        have hcast : 16 * Real.sqrt (m:ℝ)/(m:ℝ)^2 = 16/(m:ℝ)^(3/2:ℝ) := by
          field_simp [ne_of_gt hmpos]
          rw [Real.sqrt_eq_rpow]
          rw [← Real.rpow_add hmpos (1/2) (3/2)]
          norm_num
        calc (Real.log (m:ℝ))^2/(m:ℝ)^2
            ≤ 16 * Real.sqrt (m:ℝ)/(m:ℝ)^2 := div_le_div_of_nonneg_right hlog (sq_nonneg (m:ℝ))
          _ = 16/(m:ℝ)^(3/2:ℝ) := hcast
      have hsum : (∑ m ∈ Finset.Icc (X*X+1) Y, (Real.log (m:ℝ))^2/(m:ℝ)^2)
          ≤ 16 * (∑ m ∈ Finset.Icc (X*X+1) Y, 1/(m:ℝ)^(3/2:ℝ)) := by
        calc (∑ m ∈ Finset.Icc (X*X+1) Y, (Real.log (m:ℝ))^2/(m:ℝ)^2)
            ≤ ∑ m ∈ Finset.Icc (X*X+1) Y, 16/(m:ℝ)^(3/2:ℝ) := Finset.sum_le_sum hterm
          _ = 16 * (∑ m ∈ Finset.Icc (X*X+1) Y, 1/(m:ℝ)^(3/2:ℝ)) := by rw [Finset.mul_sum]; simp [div_eq_mul_inv]
      have htail : (∑ m ∈ Finset.Icc (X*X+1) Y, 1/(m:ℝ)^(3/2:ℝ)) ≤ 2/(X:ℝ) := sum_Icc_inv_pow_three_half_le X Y (by omega : 1 ≤ X) hXYsq
      calc (∑ m ∈ Finset.Icc (X*X+1) Y, (Real.log (m:ℝ))^2/(m:ℝ)^2)
          ≤ 16 * (∑ m ∈ Finset.Icc (X*X+1) Y, 1/(m:ℝ)^(3/2:ℝ)) := hsum
        _ ≤ 16 * (2/(X:ℝ)) := mul_le_mul_of_nonneg_left htail (by norm_num)
        _ = 32/(X:ℝ) := by ring
    have hsplit : Finset.Icc (X+1) Y = Finset.Icc (X+1) (X*X) ∪ Finset.Icc (X*X+1) Y := by
      ext m
      rw [Finset.mem_Icc, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      constructor
      · intro h
        by_cases h3 : m ≤ X*X
        · left; exact ⟨h.1, h3⟩
        · right; exact ⟨Nat.succ_le_of_lt (Nat.lt_of_not_ge h3), h.2⟩
      · intro h
        rcases h with h | h
        · exact ⟨h.1, le_trans h.2 hXYsq⟩
        · have hXX : X ≤ X*X := by nlinarith [hX]
          exact ⟨le_trans (Nat.succ_le_succ hXX) h.1, h.2⟩
    rw [hsplit]
    have hdisj : Disjoint (Finset.Icc (X+1) (X*X)) (Finset.Icc (X*X+1) Y) := by
      exact Finset.disjoint_left.mpr (by
        intro m hm1 hm2
        have hm1' := Finset.mem_Icc.mp hm1
        have hm2' := Finset.mem_Icc.mp hm2
        exact (Nat.not_succ_le_self (X*X)) (le_trans hm2'.1 hm1'.2))
    rw [Finset.sum_union hdisj]
    · have hsum : (∑ m ∈ Finset.Icc (X+1) (X*X), (Real.log (m:ℝ))^2/(m:ℝ)^2)
          + (∑ m ∈ Finset.Icc (X*X+1) Y, (Real.log (m:ℝ))^2/(m:ℝ)^2)
          ≤ 4 * (Real.log (X:ℝ))^2/(X:ℝ) + 32/(X:ℝ) := add_le_add hsmall hlarge
      have hfin : 4 * (Real.log (X:ℝ))^2/(X:ℝ) + 32/(X:ℝ) ≤ 50 * (Real.log (X:ℝ))^2/(X:ℝ) := by
        field_simp [ne_of_gt hXpos]
        nlinarith [hlogX1]
      exact le_trans hsum hfin
  · have hsub : Finset.Icc (X+1) Y ⊆ Finset.Icc (X+1) (X*X) := by
      intro m hm
      have hmmem := Finset.mem_Icc.mp hm
      exact (Finset.mem_Icc.mpr ⟨hmmem.1, le_trans hmmem.2 (le_of_not_ge hXYsq)⟩)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (by
      intro m hm hms
      exact div_nonneg (sq_nonneg (Real.log (m:ℝ))) (sq_nonneg (m:ℝ)))
    have hsmall : (∑ m ∈ Finset.Icc (X+1) (X*X), (Real.log (m:ℝ))^2/(m:ℝ)^2) ≤ 4 * (Real.log (X:ℝ))^2/(X:ℝ) := by
      have hlogm : ∀ m ∈ Finset.Icc (X+1) (X*X), Real.log (m:ℝ) ≤ 2 * Real.log (X:ℝ) := by
        intro m hm
        have hmle : m ≤ X*X := (Finset.mem_Icc.mp hm).2
        have hmge : X+1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmpos : (0:ℝ) < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hmR : (m:ℝ) ≤ (X:ℝ)^2 := by
          calc (m:ℝ) ≤ ((X*X:ℕ):ℝ) := by exact_mod_cast hmle
            _ = (X:ℝ)^2 := by rw [Nat.cast_mul]; ring
        have hlogm' : Real.log (m:ℝ) ≤ Real.log ((X:ℝ)^2) := Real.log_le_log hmpos hmR
        have hlogX2 : Real.log ((X:ℝ)^2) = 2 * Real.log (X:ℝ) := by
          simpa using (Real.log_pow (X:ℝ) 2)
        linarith
      have hterm : ∀ m ∈ Finset.Icc (X+1) (X*X), (Real.log (m:ℝ))^2/(m:ℝ)^2 ≤ 4 * (Real.log (X:ℝ))^2 * (1/(m:ℝ)^2) := by
        intro m hm
        have hmge : X+1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hlm := hlogm m hm
        have h0 : (0:ℝ) ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
        have hsq : (Real.log (m:ℝ))^2 ≤ (2 * Real.log (X:ℝ))^2 := pow_le_pow_left₀ h0 hlm 2
        have hsq2 : (2 * Real.log (X:ℝ))^2 = 4 * (Real.log (X:ℝ))^2 := by ring
        calc (Real.log (m:ℝ))^2/(m:ℝ)^2
            = (Real.log (m:ℝ))^2 * (1/(m:ℝ)^2) := by ring
          _ ≤ 4 * (Real.log (X:ℝ))^2 * (1/(m:ℝ)^2) := by
              rw [hsq2] at hsq
              exact mul_le_mul_of_nonneg_right hsq (by positivity)
      have hsum : (∑ m ∈ Finset.Icc (X+1) (X*X), (Real.log (m:ℝ))^2/(m:ℝ)^2)
          ≤ 4 * (Real.log (X:ℝ))^2 * (∑ m ∈ Finset.Icc (X+1) (X*X), 1/(m:ℝ)^2) := by
        calc (∑ m ∈ Finset.Icc (X+1) (X*X), (Real.log (m:ℝ))^2/(m:ℝ)^2)
            ≤ ∑ m ∈ Finset.Icc (X+1) (X*X), 4 * (Real.log (X:ℝ))^2 * (1/(m:ℝ)^2) := Finset.sum_le_sum hterm
          _ = 4 * (Real.log (X:ℝ))^2 * (∑ m ∈ Finset.Icc (X+1) (X*X), 1/(m:ℝ)^2) := by rw [Finset.mul_sum]
      have htail : (∑ m ∈ Finset.Icc (X+1) (X*X), 1/(m:ℝ)^2) ≤ 1/(X:ℝ) := sum_Icc_inv_sq_le_inv X (X*X) (by omega : 1 ≤ X) (by nlinarith [hX])
      calc (∑ m ∈ Finset.Icc (X+1) (X*X), (Real.log (m:ℝ))^2/(m:ℝ)^2)
          ≤ 4 * (Real.log (X:ℝ))^2 * (∑ m ∈ Finset.Icc (X+1) (X*X), 1/(m:ℝ)^2) := hsum
        _ ≤ 4 * (Real.log (X:ℝ))^2 * (1/(X:ℝ)) := mul_le_mul_of_nonneg_left htail (by positivity)
        _ = 4 * (Real.log (X:ℝ))^2/(X:ℝ) := by ring
    have hfin : 4 * (Real.log (X:ℝ))^2/(X:ℝ) ≤ 50 * (Real.log (X:ℝ))^2/(X:ℝ) := by
      field_simp [ne_of_gt hXpos]
      nlinarith [hlogX1]
    exact le_trans (le_trans hle hsmall) hfin

/-- Tight sum bound: `Σ_{p|N} 1/p ≤ C·(log(log(log N)) + 1)` (Mertens' second theorem, split at logN). -/
lemma sum_inv_primeFactors_le_logloglog :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ)) ≤ C * (Real.log (Real.log (Real.log (N:ℝ))) + 1) := by
  rcases mertens_second_nat with ⟨Cm, hCm, Nm, hm⟩
  refine ⟨Cm + 2, by positivity, max Nm (max 10000000 (Nat.ceil (Real.exp (Nm:ℝ)))), ?_⟩
  intro N hN
  have hNm : Nm ≤ N := le_trans (le_max_left _ _) hN
  have hNbig : (10000000 : ℕ) ≤ N :=
    le_trans (le_max_left 10000000 (Nat.ceil (Real.exp (Nm:ℝ)))) (le_trans (le_max_right Nm _) hN)
  have hNpos : 0 < N := by omega
  have hN3 : 3 ≤ N := by omega
  set L : ℝ := Real.log (N:ℝ) with hLdef
  set LL : ℝ := Real.log L with hLLdef
  set LLL : ℝ := Real.log LL with hLLLdef
  have h_exp2 : Real.exp 2 < 10 := by
    have he : Real.exp 1 < 3 := Real.exp_one_lt_three
    have he_pos : (0:ℝ) < Real.exp 1 := Real.exp_pos 1
    have h1 : Real.exp 1 * Real.exp 1 < 3 * Real.exp 1 := mul_lt_mul_of_pos_right he he_pos
    have h2 : 3 * Real.exp 1 < 3 * 3 := mul_lt_mul_of_pos_left he (by norm_num : (0:ℝ) < 3)
    have h3 : Real.exp 1 * Real.exp 1 < 3 * 3 := lt_trans h1 h2
    have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      have h := Real.exp_add (1:ℝ) (1:ℝ)
      norm_num at h
      exact h
    rw [h4.symm] at h3
    norm_num at h3
    exact lt_trans h3 (by norm_num : (9:ℝ) < 10)
  have hlog10_gt_2 : (2:ℝ) < Real.log 10 := by
    have h := Real.log_lt_log (Real.exp_pos 2) h_exp2
    rw [Real.log_exp] at h
    exact h
  have hLbig : (10:ℝ) < L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 10000000) (by exact_mod_cast hNbig : (10000000:ℝ) ≤ (N:ℝ))
    have hlogpow : Real.log (10000000:ℝ) = 7 * Real.log 10 := by
      rw [show (10000000:ℝ) = (10:ℝ)^7 by norm_num]
      rw [Real.log_pow 10 7]
      norm_num
    rw [hlogpow, ← hLdef] at h
    have h14 : (10:ℝ) < 7 * Real.log 10 := by nlinarith [hlog10_gt_2]
    exact lt_of_lt_of_le h14 h
  have hL1 : (1:ℝ) < L := by linarith
  have hLpos : (0:ℝ) < L := by linarith
  have hLL1 : (1:ℝ) < LL := by
    rw [hLLdef]
    have hlog10 : (1:ℝ) < Real.log 10 := by
      have h' := Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_three (by norm_num : (3:ℝ) < 10))
      rw [Real.log_exp] at h'
      exact h'
    have h := Real.log_lt_log (by norm_num : (0:ℝ) < 10) hLbig
    exact lt_trans hlog10 h
  have hLLpos : (0:ℝ) < LL := by linarith
  have hLLL_nonneg : (0:ℝ) ≤ LLL := by rw [hLLLdef]; exact Real.log_nonneg (le_of_lt hLL1)
  have hLLLpos : (0:ℝ) < LLL := by rw [hLLLdef]; exact Real.log_pos hLL1
  set n : ℕ := Nat.floor L with hndef
  have hnpos : 0 < n := by
    rw [hndef]
    exact Nat.floor_pos.mpr (le_of_lt hL1)
  have hn2 : 2 ≤ n := by
    rw [hndef]
    have h := Nat.floor_mono (le_of_lt hLbig)
    norm_num at h
    omega
  have hn1 : 1 < n := by omega
  have hnL : (n:ℝ) ≤ L := by rw [hndef]; exact Nat.floor_le (by linarith : (0:ℝ) ≤ L)
  have hNm' : Nm ≤ n := by
    have hNceil : (Real.exp (Nm:ℝ)) ≤ (N:ℝ) := by
      have h : Nat.ceil (Real.exp (Nm:ℝ)) ≤ N :=
        le_trans (le_max_right 10000000 (Nat.ceil (Real.exp (Nm:ℝ)))) (le_trans (le_max_right Nm _) hN)
      exact (Nat.ceil_le.mp h : Real.exp (Nm:ℝ) ≤ (N:ℝ))
    have hlogNm : (Nm:ℝ) ≤ L := by
      have h := Real.log_le_log (Real.exp_pos (Nm:ℝ)) hNceil
      rw [Real.log_exp] at h
      rw [hLdef]
      exact h
    rw [hndef]
    exact Nat.le_floor hlogNm
  have hsmall_sub : (∑ p ∈ N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L), (1:ℝ)/(p:ℝ))
      ≤ ∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, (1:ℝ)/(p:ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intro p hp hps; positivity)
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_filter]
    have hpn : p ≤ n := by
      rw [hndef]
      exact Nat.le_floor hp.2
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpn), Nat.prime_of_mem_primeFactors hp.1⟩
  have hlog_n : Real.log (Real.log (n:ℝ)) ≤ LLL := by
    have hlogL : Real.log (n:ℝ) ≤ Real.log L := Real.log_le_log (by exact_mod_cast hnpos : (0:ℝ) < (n:ℝ)) hnL
    have h := Real.log_le_log (Real.log_pos (by exact_mod_cast hn1 : (1:ℝ) < (n:ℝ))) hlogL
    rw [hLLLdef, hLLdef]
    exact h
  have hsmall : (∑ p ∈ N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L), (1:ℝ)/(p:ℝ))
      ≤ Cm + LLL := by
    have h := hm n hNm'
    calc (∑ p ∈ N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L), (1:ℝ)/(p:ℝ))
        ≤ ∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, (1:ℝ)/(p:ℝ) := hsmall_sub
      _ ≤ Cm + Real.log (Real.log (n:ℝ)) := h
      _ ≤ Cm + LLL := by nlinarith [hlog_n]
  have hlarge : (∑ p ∈ N.primeFactors.filter (fun p : ℕ => L < (p:ℝ)), (1:ℝ)/(p:ℝ))
      ≤ L / (L * Real.log L) := by
    have h := sum_inv_primeFactors_gt_le_gen N L hN3 hL1
    simpa [hLdef] using h
  have hlarge_simp : L / (L * Real.log L) ≤ 1 := by
    rw [div_le_iff₀ (mul_pos hLpos (Real.log_pos hL1))]
    calc L = L * 1 := by ring
      _ ≤ L * Real.log L := mul_le_mul_of_nonneg_left (le_of_lt hLL1) (le_of_lt hLpos)
      _ = 1 * (L * Real.log L) := by ring
  have hsplit : N.primeFactors = N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L) ∪ N.primeFactors.filter (fun p : ℕ => L < (p:ℝ)) := by
    ext p
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h : (p:ℝ) ≤ L
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, lt_of_not_ge h⟩
    · intro h
      exact h.elim (fun h => h.1) (fun h => h.1)
  have hdisj : Disjoint (N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L)) (N.primeFactors.filter (fun p : ℕ => L < (p:ℝ))) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [Finset.mem_filter] at h1 h2
    linarith
  calc (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ))
      = (∑ p ∈ N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L), (1:ℝ)/(p:ℝ))
          + (∑ p ∈ N.primeFactors.filter (fun p : ℕ => L < (p:ℝ)), (1:ℝ)/(p:ℝ)) := by
            conv_lhs => rw [hsplit]
            exact Finset.sum_union (M := ℝ) (f := fun p : ℕ => (1:ℝ)/(p:ℝ)) hdisj
    _ ≤ (Cm + LLL) + 1 := add_le_add hsmall (le_trans hlarge hlarge_simp)
    _ ≤ (Cm + 2) * (LLL + 1) := by
            have hdiff : (0:ℝ) ≤ Cm * LLL + LLL + 1 := by
              exact add_nonneg (add_nonneg (mul_nonneg (le_of_lt hCm) hLLL_nonneg) hLLL_nonneg) (by norm_num)
            calc (Cm + LLL) + 1
                = (Cm + 2) * (LLL + 1) - (Cm * LLL + LLL + 1) := by ring
              _ ≤ (Cm + 2) * (LLL + 1) := sub_le_self _ hdiff
    _ = (Cm + 2) * (Real.log (Real.log (Real.log (N:ℝ))) + 1) := by
            rw [hLLLdef, hLLdef, hLdef]

lemma B_le_exp_sum_inv (N : ℕ) :
    Goldbach.FejerSum.B N ≤ Real.exp (2 * (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ))) := by
  unfold Goldbach.FejerSum.B
  have hprod : (∏ p ∈ N.primeFactors, (1 + 2/(p:ℝ))) ≤ ∏ p ∈ N.primeFactors, Real.exp (2/(p:ℝ)) := by
    refine Finset.prod_le_prod ?_ ?_
    · intro p hp
      positivity
    · intro p hp
      have h := Real.add_one_le_exp (2/(p:ℝ))
      simpa [add_comm] using h
  have hexp : (∏ p ∈ N.primeFactors, Real.exp (2/(p:ℝ))) = Real.exp (∑ p ∈ N.primeFactors, 2/(p:ℝ)) := by
    exact (Real.exp_sum N.primeFactors (fun p : ℕ => 2/(p:ℝ))).symm
  have hsum : (∑ p ∈ N.primeFactors, 2/(p:ℝ)) = 2 * (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  calc Goldbach.FejerSum.B N
      = ∏ p ∈ N.primeFactors, (1 + 2/(p:ℝ)) := by rfl
    _ ≤ ∏ p ∈ N.primeFactors, Real.exp (2/(p:ℝ)) := hprod
    _ = Real.exp (∑ p ∈ N.primeFactors, 2/(p:ℝ)) := hexp
    _ = Real.exp (2 * (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ))) := by rw [hsum]

/-- `singularSeries N ≤ 4·twinPrimeConst·B N` (N ≥ 3). -/
lemma singularSeries_le_B (N : ℕ) (hN : 3 ≤ N) :
    singularSeries N ≤ 4 * twinPrimeConst * Goldbach.FejerSum.B N := by
  unfold singularSeries
  by_cases h2 : 2 ∣ N
  · rw [if_pos h2]
    have hprod : (∏ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), ((p-1)/(p-2):ℝ))
        ≤ 2 * Goldbach.FejerSum.B N := by
      let s : Finset ℕ := (Finset.range (N+1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N)
      let f : ℕ → ℝ := fun p => ((p-1)/(p-2):ℝ)
      have hsplit : (∏ p ∈ s, f p) = (if 3 ∣ N then f 3 else 1) * (∏ p ∈ s.filter (fun p => p ≠ 3), f p) := by
        have hunion : s = s.filter (fun p => p = 3) ∪ s.filter (fun p => p ≠ 3) := by
          ext p
          by_cases h : p = 3 <;> simp [h]
        have hdisj : Disjoint (s.filter (fun p => p = 3)) (s.filter (fun p => p ≠ 3)) := by
          rw [Finset.disjoint_left]
          intro p h1 h2
          rw [Finset.mem_filter] at h1 h2
          omega
        conv_lhs => rw [hunion]
        rw [Finset.prod_union hdisj]
        have hp3 : (∏ p ∈ s.filter (fun p => p = 3), f p) = (if 3 ∣ N then f 3 else 1) := by
          by_cases h3N : 3 ∣ N
          · have h3s : 3 ∈ s := by
              dsimp [s]
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_range.mpr (by omega : 3 < N + 1), ⟨Nat.prime_three, by norm_num, h3N⟩⟩
            have h : s.filter (fun p => p = 3) = {3} := by
              ext p
              rw [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · intro hp; exact hp.2
              · intro hp; subst hp; exact ⟨h3s, rfl⟩
            rw [h]
            simpa [h3N]
          · have h : s.filter (fun p => p = 3) = ∅ := by
              ext p
              rw [Finset.mem_filter]
              constructor
              · intro hp
                have hp3 : p = 3 := hp.2
                subst hp3
                have hps : 3 ∈ s := hp.1
                dsimp [s] at hps
                rw [Finset.mem_filter] at hps
                exact False.elim (h3N hps.2.2.2)
              · intro hp
                exact False.elim (by simpa using hp)
            rw [h]
            simpa [h3N]
        rw [hp3]
      have h3factor : (if 3 ∣ N then f 3 else 1) ≤ 2 := by
        by_cases h3 : 3 ∣ N <;> norm_num [h3, f]
      have hprod_gt3 : (∏ p ∈ s.filter (fun p => p ≠ 3), f p)
          ≤ ∏ p ∈ N.primeFactors, (1 + 2/(p:ℝ)) := by
        have hsubset : s.filter (fun p => p ≠ 3) ⊆ N.primeFactors := by
          intro p hp
          rw [Finset.mem_filter] at hp
          have hps : p ∈ s := hp.1
          rw [Finset.mem_filter] at hps
          rw [Nat.mem_primeFactors]
          exact ⟨hps.2.1, hps.2.2.2, by omega⟩
        have hle_f : (∏ p ∈ s.filter (fun p => p ≠ 3), f p) ≤ ∏ p ∈ s.filter (fun p => p ≠ 3), (1 + 2/(p:ℝ)) := by
          refine Finset.prod_le_prod ?_ ?_
          · intro p hp
            rw [Finset.mem_filter] at hp
            have hps : p ∈ s := hp.1
            rw [Finset.mem_filter] at hps
            unfold f
            exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ p))) (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ p)))
          · intro p hp
            rw [Finset.mem_filter] at hp
            have hps : p ∈ s := hp.1
            rw [Finset.mem_filter] at hps
            unfold f
            have hp2pos : (0:ℝ) < (p:ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < p))
            have hppos : (0:ℝ) < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
            have hp4 : (4:ℝ) ≤ (p:ℝ) := by exact_mod_cast (by omega : 4 ≤ p)
            field_simp [ne_of_gt hp2pos, ne_of_gt hppos]
            nlinarith [hp4]
        have hsubset_le : (∏ p ∈ s.filter (fun p => p ≠ 3), (1 + 2/(p:ℝ))) ≤ ∏ p ∈ N.primeFactors, (1 + 2/(p:ℝ)) := by
          refine Finset.prod_le_prod_of_subset_of_one_le hsubset ?_ ?_
          · intro p hp; positivity
          · intro p hp hps
            exact le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 2/(p:ℝ))
        exact le_trans hle_f hsubset_le
      calc (∏ p ∈ s, f p)
          = (if 3 ∣ N then f 3 else 1) * (∏ p ∈ s.filter (fun p => p ≠ 3), f p) := hsplit
        _ ≤ 2 * (∏ p ∈ s.filter (fun p => p ≠ 3), f p) := by
              exact mul_le_mul_of_nonneg_right h3factor (by
                exact Finset.prod_nonneg (by
                  intro p hp
                  rw [Finset.mem_filter] at hp
                  have hps : p ∈ s := hp.1
                  rw [Finset.mem_filter] at hps
                  unfold f
                  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ p))) (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ p)))))
        _ ≤ 2 * (∏ p ∈ N.primeFactors, (1 + 2/(p:ℝ))) := by
              exact mul_le_mul_of_nonneg_left hprod_gt3 (by norm_num : (0:ℝ) ≤ 2)
        _ = 2 * Goldbach.FejerSum.B N := by rfl
    have hfin : 2 * twinPrimeConst * (∏ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), ((p-1)/(p-2):ℝ))
        ≤ 2 * twinPrimeConst * (2 * Goldbach.FejerSum.B N) := by
      exact mul_le_mul_of_nonneg_left hprod (by exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (le_of_lt twin_prime_constant_pos))
    nlinarith [hfin]
  · rw [if_neg h2]
    simp
    exact mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (le_of_lt twin_prime_constant_pos)) (by
      unfold Goldbach.FejerSum.B
      exact Finset.prod_nonneg (by intro p hp; positivity))

/-- `singularSeries N ≤ C·(loglogN)^K` (for large N; tight bound). -/
lemma singularSeries_le_loglog :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      singularSeries N ≤ C * (Real.log (Real.log (N:ℝ)))^K := by
  rcases sum_inv_primeFactors_le_logloglog with ⟨Csum, hCsum, Nsum, hsum⟩
  refine ⟨4 * twinPrimeConst * Real.exp (2 * Csum), ?_, 2 * Csum, ?_, max (Nsum + 1) 3, ?_⟩
  · exact mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) twin_prime_constant_pos) (Real.exp_pos (2*Csum))
  · positivity
  · intro N hN
    have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
    have hsumN : (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ)) ≤ Csum * (Real.log (Real.log (Real.log (N:ℝ))) + 1) :=
      hsum N (le_trans (Nat.le_succ Nsum) (le_trans (le_max_left (Nsum+1) 3) hN))
    have hB : Goldbach.FejerSum.B N ≤ Real.exp (2 * (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ))) := B_le_exp_sum_inv N
    have hexp : Real.exp (2 * (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ))) ≤ Real.exp (2 * (Csum * (Real.log (Real.log (Real.log (N:ℝ))) + 1))) := by
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsumN (by norm_num : (0:ℝ) ≤ 2))
    have hLLpos : 0 < Real.log (Real.log (N:ℝ)) := by
      have hlog3 : (1:ℝ) < Real.log 3 := by
        have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
        rw [Real.log_exp] at h
        exact h
      have hlogN : Real.log 3 ≤ Real.log (N:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN3)
      exact Real.log_pos (lt_of_lt_of_le hlog3 hlogN)
    have hfinal : Real.exp (2 * (Csum * (Real.log (Real.log (Real.log (N:ℝ))) + 1)))
        = Real.exp (2 * Csum) * (Real.log (Real.log (N:ℝ)))^(2 * Csum) := by
      have hrpow : Real.exp (2 * Csum * Real.log (Real.log (Real.log (N:ℝ)))) = (Real.log (Real.log (N:ℝ)))^(2 * Csum) := by
        have h := (Real.rpow_def_of_pos hLLpos (2*Csum)).symm
        rw [show (2 * Csum * Real.log (Real.log (Real.log (N:ℝ)))) = (Real.log (Real.log (Real.log (N:ℝ))) * (2 * Csum)) by ring]
        exact h
      calc Real.exp (2 * (Csum * (Real.log (Real.log (Real.log (N:ℝ))) + 1)))
          = Real.exp (2 * Csum * Real.log (Real.log (Real.log (N:ℝ))) + 2 * Csum) := by ring_nf
        _ = Real.exp (2 * Csum * Real.log (Real.log (Real.log (N:ℝ)))) * Real.exp (2 * Csum) := by rw [Real.exp_add]
        _ = (Real.log (Real.log (N:ℝ)))^(2 * Csum) * Real.exp (2 * Csum) := by rw [hrpow]
        _ = Real.exp (2 * Csum) * (Real.log (Real.log (N:ℝ)))^(2 * Csum) := by ring
    calc singularSeries N
        ≤ 4 * twinPrimeConst * Goldbach.FejerSum.B N := singularSeries_le_B N hN3
      _ ≤ 4 * twinPrimeConst * Real.exp (2 * (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ))) := mul_le_mul_of_nonneg_left hB (by exact mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (le_of_lt twin_prime_constant_pos))
      _ ≤ 4 * twinPrimeConst * Real.exp (2 * (Csum * (Real.log (Real.log (Real.log (N:ℝ))) + 1))) := mul_le_mul_of_nonneg_left hexp (by exact mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (le_of_lt twin_prime_constant_pos))
      _ = 4 * twinPrimeConst * (Real.exp (2 * Csum) * (Real.log (Real.log (N:ℝ)))^(2 * Csum)) := by rw [hfinal]
      _ = (4 * twinPrimeConst * Real.exp (2 * Csum)) * (Real.log (Real.log (N:ℝ)))^(2 * Csum) := by ring

/-- Truncation error `|𝔖_trunc(2n) − 𝔖(2n)| = o(1)` (even N=2n). -/
lemma truncation_even_o :
    Tendsto (fun n : ℕ => |singularSeriesTruncated (2*n) (Nat.floor (paramP (2*n))) - singularSeries (2*n)|) atTop (nhds 0) := by
  rcases singularSeries_le_loglog with ⟨Cs, hCs, K, hK, N₀, hS⟩
  rcases singular_series_truncation with ⟨C, x₀, hC, h⟩
  let L : ℕ → ℝ := fun n => Real.log (2 * (n:ℝ))
  have hratio : Tendsto (fun n : ℕ => (Real.log (L n))^(K+1) / (L n)^(1/4:ℝ)) atTop (nhds 0) := by
    have hlo := isLittleO_log_rpow_rpow_atTop (s := (1/4:ℝ)) (K+1) (by norm_num : (0:ℝ) < 1/4)
    exact hlo.tendsto_div_nhds_zero.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
  have h_ratio_o : Asymptotics.IsLittleO atTop (fun n : ℕ => (Real.log (L n))^(K+1) / (L n)^(1/4:ℝ)) (fun _ : ℕ => (1:ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr hratio
  have hgO : Asymptotics.IsBigO atTop
      (fun n : ℕ => singularSeries (2*n) * (Real.log (L n) / (L n)^(1/4:ℝ)))
      (fun n : ℕ => (Real.log (L n))^(K+1) / (L n)^(1/4:ℝ)) := by
    refine Asymptotics.IsBigO.of_bound Cs ?_
    filter_upwards [eventually_ge_atTop (N₀ / 2 + 1), eventually_ge_atTop 2] with n hnN hn2
    have h2n : N₀ ≤ 2*n := by omega
    have hs : singularSeries (2*n) ≤ Cs * (Real.log (L n))^K := by
      simpa [L, Nat.cast_mul] using hS (2*n) h2n
    have hLpos : (0:ℝ) < L n := by
      dsimp [L]
      exact Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * n))
    have hlogLpos : (0:ℝ) < Real.log (L n) := by
      have hL1 : (1:ℝ) < L n := by
        dsimp [L]
        have h4 : (4:ℝ) ≤ 2 * (n:ℝ) := by
          have hn2r : (2:ℝ) ≤ (n:ℝ) := (Nat.cast_le : (2:ℝ) ≤ (n:ℝ) ↔ 2 ≤ n).mpr hn2
          have hh := mul_le_mul_of_nonneg_left hn2r (by norm_num : (0:ℝ) ≤ 2)
          norm_num at hh
          exact hh
        have hlog4 : (1:ℝ) < Real.log 4 := by
          have hlog4' := Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_three (by norm_num : (3:ℝ) < 4))
          rwa [Real.log_exp] at hlog4'
        exact lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num : (0:ℝ) < 4) h4)
      exact Real.log_pos hL1
    have hdiv_nonneg : (0:ℝ) ≤ Real.log (L n) / (L n)^(1/4:ℝ) :=
      div_nonneg (le_of_lt hlogLpos) (Real.rpow_nonneg (le_of_lt hLpos) (1/4:ℝ))
    have hrpow : (Real.log (L n))^K * Real.log (L n) = (Real.log (L n))^(K+1) := by
      calc (Real.log (L n))^K * Real.log (L n)
          = (Real.log (L n))^K * (Real.log (L n))^1 := by congr 1; exact (Real.rpow_one (Real.log (L n))).symm
        _ = (Real.log (L n))^(K+1) := (Real.rpow_add hlogLpos K 1).symm
    have hg_nonneg : (0:ℝ) ≤ singularSeries (2*n) * (Real.log (L n) / (L n)^(1/4:ℝ)) :=
      mul_nonneg (singular_series_nonneg (2*n)) hdiv_nonneg
    have hh_nonneg : (0:ℝ) ≤ (Real.log (L n))^(K+1) / (L n)^(1/4:ℝ) :=
      div_nonneg (Real.rpow_nonneg (le_of_lt hlogLpos) (K+1)) (Real.rpow_nonneg (le_of_lt hLpos) (1/4:ℝ))
    have hcalc : singularSeries (2*n) * (Real.log (L n) / (L n)^(1/4:ℝ)) ≤ Cs * ((Real.log (L n))^(K+1) / (L n)^(1/4:ℝ)) := by
      calc singularSeries (2*n) * (Real.log (L n) / (L n)^(1/4:ℝ))
          ≤ (Cs * (Real.log (L n))^K) * (Real.log (L n) / (L n)^(1/4:ℝ)) := mul_le_mul_of_nonneg_right hs hdiv_nonneg
        _ = Cs * ((Real.log (L n))^(K+1) / (L n)^(1/4:ℝ)) := by
              calc (Cs * (Real.log (L n))^K) * (Real.log (L n) / (L n)^(1/4:ℝ))
                  = Cs * ((Real.log (L n))^K * Real.log (L n)) / (L n)^(1/4:ℝ) := by ring_nf
                _ = Cs * ((Real.log (L n))^(K+1) / (L n)^(1/4:ℝ)) := by rw [hrpow]; ring
    simpa only [Real.norm_eq_abs, abs_of_nonneg hg_nonneg, abs_of_nonneg hh_nonneg] using hcalc
  have hg_o : Asymptotics.IsLittleO atTop (fun n : ℕ => singularSeries (2*n) * (Real.log (L n) / (L n)^(1/4:ℝ))) (fun _ : ℕ => (1:ℝ)) :=
    hgO.trans_isLittleO h_ratio_o
  have hg : Tendsto (fun n : ℕ => singularSeries (2*n) * (Real.log (L n) / (L n)^(1/4:ℝ))) atTop (nhds 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp hg_o
  have hfO : Asymptotics.IsBigO atTop
      (fun n : ℕ => |singularSeriesTruncated (2*n) (Nat.floor (paramP (2*n))) - singularSeries (2*n)|)
      (fun n : ℕ => singularSeries (2*n) * (Real.log (L n) / (L n)^(1/4:ℝ))) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil x₀), eventually_ge_atTop 2] with n hn hn2
    have hx : x₀ ≤ (n:ℝ) := Nat.ceil_le.mp hn
    have hb := h (n:ℝ) hx
    have hLpos : (0:ℝ) < L n := by
      dsimp [L]
      exact Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * n))
    have hlogLpos : (0:ℝ) < Real.log (L n) := by
      have hL1 : (1:ℝ) < L n := by
        dsimp [L]
        have h4 : (4:ℝ) ≤ 2 * (n:ℝ) := by
          have hn2r : (2:ℝ) ≤ (n:ℝ) := (Nat.cast_le : (2:ℝ) ≤ (n:ℝ) ↔ 2 ≤ n).mpr hn2
          have hh := mul_le_mul_of_nonneg_left hn2r (by norm_num : (0:ℝ) ≤ 2)
          norm_num at hh
          exact hh
        have hlog4 : (1:ℝ) < Real.log 4 := by
          have hlog4' := Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_three (by norm_num : (3:ℝ) < 4))
          rwa [Real.log_exp] at hlog4'
        exact lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num : (0:ℝ) < 4) h4)
      exact Real.log_pos hL1
    have hg_nonneg : (0:ℝ) ≤ singularSeries (2*n) * (Real.log (L n) / (L n)^(1/4:ℝ)) :=
      mul_nonneg (singular_series_nonneg (2*n)) (div_nonneg (le_of_lt hlogLpos) (Real.rpow_nonneg (le_of_lt hLpos) (1/4:ℝ)))
    have hb' : |singularSeriesTruncated (2*n) (Nat.floor (paramP (2*n))) - singularSeries (2*n)| ≤ C * (singularSeries (2*n) * (Real.log (L n) / (L n)^(1/4:ℝ))) := by
      simpa only [paramP, arcCutoff, L, Nat.floor_natCast, abs_abs, abs_of_nonneg hg_nonneg] using hb
    simpa only [Real.norm_eq_abs, abs_abs, abs_of_nonneg hg_nonneg] using hb'
  exact (Asymptotics.isLittleO_one_iff ℝ).mp (hfO.trans_isLittleO hg_o)

open Goldbach.CrossTerm Goldbach.MainTermEst Goldbach.MainTerm Goldbach.MainTermSharp

lemma sharp_error_tendsto :
    Tendsto (fun N : ℕ => ‖MainSum N - (N:ℂ) * CoeffSum N + ((paramQ N / Real.pi^2 : ℝ) : ℂ) * FejerSum N‖ / (N:ℝ)) atTop (nhds 0) := by
  have hO : Asymptotics.IsBigO atTop
      (fun N : ℕ => ‖MainSum N - (N:ℂ) * CoeffSum N + ((paramQ N / Real.pi^2 : ℝ) : ℂ) * FejerSum N‖ / (N:ℝ))
      (fun N : ℕ => (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          |ramanujanSum q N| * ((moebius q)^2 / (eulerPhi q)^2) * (((q:ℝ)^2 * (paramQ N)^2) / (Real.pi^3 * (N:ℝ)))) / (N:ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (1:ℝ) ?_
    filter_upwards [eventually_two_paramP_sq_le_N, eventually_ge_atTop 3] with N hNN hN3
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hle := Cmin_main_sharp_error N hNN
    have hnonneg : (0:ℝ) ≤ (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          |ramanujanSum q N| * ((moebius q)^2 / (eulerPhi q)^2) * (((q:ℝ)^2 * (paramQ N)^2) / (Real.pi^3 * (N:ℝ)))) / (N:ℝ) := by
      exact div_nonneg (Finset.sum_nonneg (by intro q hq; positivity)) (le_of_lt hNpos)
    calc ‖‖MainSum N - (N:ℂ) * CoeffSum N + ((paramQ N / Real.pi^2 : ℝ) : ℂ) * FejerSum N‖ / (N:ℝ)‖
        = ‖MainSum N - (N:ℂ) * CoeffSum N + ((paramQ N / Real.pi^2 : ℝ) : ℂ) * FejerSum N‖ / (N:ℝ) := by
              rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hNpos))]
      _ ≤ (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          |ramanujanSum q N| * ((moebius q)^2 / (eulerPhi q)^2) * (((q:ℝ)^2 * (paramQ N)^2) / (Real.pi^3 * (N:ℝ)))) / (N:ℝ) := by
              exact div_le_div_of_nonneg_right hle (le_of_lt hNpos)
      _ = (1:ℝ) * ‖(∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          |ramanujanSum q N| * ((moebius q)^2 / (eulerPhi q)^2) * (((q:ℝ)^2 * (paramQ N)^2) / (Real.pi^3 * (N:ℝ)))) / (N:ℝ)‖ := by
              rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
              ring
  have h_ratio_o : Asymptotics.IsLittleO atTop
      (fun N : ℕ => (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          |ramanujanSum q N| * ((moebius q)^2 / (eulerPhi q)^2) * (((q:ℝ)^2 * (paramQ N)^2) / (Real.pi^3 * (N:ℝ)))) / (N:ℝ))
      (fun _ : ℕ => (1:ℝ)) := (Asymptotics.isLittleO_one_iff ℝ).mpr sharp_error_o
  exact (Asymptotics.isLittleO_one_iff ℝ).mp (hO.trans_isLittleO h_ratio_o)

set_option maxHeartbeats 3200000 in
lemma mainTerm_even_o :
    Tendsto (fun n : ℕ => ‖Goldbach.CrossTerm.mainTerm (2*n) - ((2*n : ℕ) : ℂ) * ((singularSeries (2*n) : ℝ) : ℂ)‖ / ((2*n : ℕ) : ℝ)) atTop (nhds 0) := by
  have h2n : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    exact tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by norm_num : 0 < 2)) tendsto_id
  have hC : Tendsto (fun n : ℕ => ‖((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖ / ((2*n : ℕ) : ℝ)) atTop (nhds 0) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        (paramQ (2*n) / Real.pi^2 : ℝ) * |FejerSumR (2*n)| / ((2*n : ℕ) : ℝ)
          = ‖((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖ / ((2*n : ℕ) : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hnorm : ‖((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖ = |paramQ (2*n) / Real.pi^2| * ‖FejerSum (2*n)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hFejer : ‖FejerSum (2*n)‖ = |FejerSumR (2*n)| := by
        rw [FejerSum_eq_ofReal_FejerSumR (2*n)]
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hQpos : (0:ℝ) ≤ paramQ (2*n) / Real.pi^2 := by
        have hQ : (0:ℝ) < paramQ (2*n) := by dsimp [paramQ]; exact arcScale_pos (2*n) (Nat.mul_pos (by norm_num : 0 < 2) (by omega : 0 < n))
        exact div_nonneg (le_of_lt hQ) (le_of_lt (sq_pos_of_pos Real.pi_pos))
      rw [hnorm, hFejer]
      rw [abs_of_nonneg hQpos]
    have hmain : Tendsto (fun n : ℕ => (paramQ (2*n) / Real.pi^2 : ℝ) * |FejerSumR (2*n)| / ((2*n : ℕ) : ℝ)) atTop (nhds 0) := by
      simpa [Function.comp_def] using (FejerSum_correction_o.comp h2n)
    exact hmain.congr' heq
  have hA_even : Tendsto (fun n : ℕ => ‖MainSum (2*n) - ((2*n : ℕ) : ℂ) * CoeffSum (2*n) + ((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖ / ((2*n : ℕ) : ℝ)) atTop (nhds 0) :=
    sharp_error_tendsto.comp h2n
  have hB : Tendsto (fun n : ℕ => |singularSeriesTruncated (2*n) (Nat.floor (paramP (2*n))) - singularSeries (2*n)|) atTop (nhds 0) := truncation_even_o
  have hbound : ∀ n : ℕ, ‖Goldbach.CrossTerm.mainTerm (2*n) - ((2*n : ℕ) : ℂ) * ((singularSeries (2*n) : ℝ) : ℂ)‖ / ((2*n : ℕ) : ℝ)
      ≤ ‖MainSum (2*n) - ((2*n : ℕ) : ℂ) * CoeffSum (2*n) + ((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖ / ((2*n : ℕ) : ℝ)
          + |singularSeriesTruncated (2*n) (Nat.floor (paramP (2*n))) - singularSeries (2*n)|
          + ‖((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖ / ((2*n : ℕ) : ℝ) := by
    intro n
    by_cases h : n = 0
    · subst h
      simp [div_zero, abs_nonneg]
    · have hdecomp := mainTerm_sub_singularSeries_decomp (2*n)
      have htri : ‖Goldbach.CrossTerm.mainTerm (2*n) - ((2*n : ℕ) : ℂ) * ((singularSeries (2*n) : ℝ) : ℂ)‖
          ≤ ‖MainSum (2*n) - ((2*n : ℕ) : ℂ) * CoeffSum (2*n) + ((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖
            + ‖((2*n : ℕ) : ℂ) * ((singularSeriesTruncated (2*n) (Nat.floor (paramP (2*n))) - singularSeries (2*n) : ℝ) : ℂ)‖
            + ‖((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖ := by
        rw [hdecomp]
        calc ‖MainSum (2*n) - ((2*n : ℕ) : ℂ) * CoeffSum (2*n) + ((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)
                + ((2*n : ℕ) : ℂ) * ((singularSeriesTruncated (2*n) (Nat.floor (paramP (2*n))) - singularSeries (2*n) : ℝ) : ℂ)
                - ((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖
            ≤ ‖MainSum (2*n) - ((2*n : ℕ) : ℂ) * CoeffSum (2*n) + ((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)
                + ((2*n : ℕ) : ℂ) * ((singularSeriesTruncated (2*n) (Nat.floor (paramP (2*n))) - singularSeries (2*n) : ℝ) : ℂ)‖
              + ‖((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖ := norm_sub_le _ _
          _ ≤ (‖MainSum (2*n) - ((2*n : ℕ) : ℂ) * CoeffSum (2*n) + ((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖
              + ‖((2*n : ℕ) : ℂ) * ((singularSeriesTruncated (2*n) (Nat.floor (paramP (2*n))) - singularSeries (2*n) : ℝ) : ℂ)‖)
              + ‖((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖ := by
                exact add_le_add_left (norm_add_le _ _) _
          _ = ‖MainSum (2*n) - ((2*n : ℕ) : ℂ) * CoeffSum (2*n) + ((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖
              + ‖((2*n : ℕ) : ℂ) * ((singularSeriesTruncated (2*n) (Nat.floor (paramP (2*n))) - singularSeries (2*n) : ℝ) : ℂ)‖
              + ‖((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖ := by rw [add_assoc]
      have hBnorm : ‖((2*n : ℕ) : ℂ) * ((singularSeriesTruncated (2*n) (Nat.floor (paramP (2*n))) - singularSeries (2*n) : ℝ) : ℂ)‖
          = ((2*n : ℕ) : ℝ) * |singularSeriesTruncated (2*n) (Nat.floor (paramP (2*n))) - singularSeries (2*n)| := by
        have hnorm2n : ‖((2*n : ℕ) : ℂ)‖ = ((2*n : ℕ) : ℝ) := by
          exact Complex.norm_natCast (2*n)
        rw [norm_mul, hnorm2n, Complex.norm_real, Real.norm_eq_abs]
      have h2npos : (0:ℝ) < ((2*n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2*n)
      calc ‖Goldbach.CrossTerm.mainTerm (2*n) - ((2*n : ℕ) : ℂ) * ((singularSeries (2*n) : ℝ) : ℂ)‖ / ((2*n : ℕ) : ℝ)
          ≤ (‖MainSum (2*n) - ((2*n : ℕ) : ℂ) * CoeffSum (2*n) + ((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖
              + ‖((2*n : ℕ) : ℂ) * ((singularSeriesTruncated (2*n) (Nat.floor (paramP (2*n))) - singularSeries (2*n) : ℝ) : ℂ)‖
              + ‖((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖) / ((2*n : ℕ) : ℝ) := div_le_div_of_nonneg_right htri (le_of_lt h2npos)
        _ = ‖MainSum (2*n) - ((2*n : ℕ) : ℂ) * CoeffSum (2*n) + ((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖ / ((2*n : ℕ) : ℝ)
            + ‖((2*n : ℕ) : ℂ) * ((singularSeriesTruncated (2*n) (Nat.floor (paramP (2*n))) - singularSeries (2*n) : ℝ) : ℂ)‖ / ((2*n : ℕ) : ℝ)
            + ‖((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖ / ((2*n : ℕ) : ℝ) := by ring
        _ = ‖MainSum (2*n) - ((2*n : ℕ) : ℂ) * CoeffSum (2*n) + ((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖ / ((2*n : ℕ) : ℝ)
            + |singularSeriesTruncated (2*n) (Nat.floor (paramP (2*n))) - singularSeries (2*n)|
            + ‖((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖ / ((2*n : ℕ) : ℝ) := by
                rw [hBnorm]
                field_simp [ne_of_gt h2npos]
  have hsum : Tendsto (fun n : ℕ =>
      ‖MainSum (2*n) - ((2*n : ℕ) : ℂ) * CoeffSum (2*n) + ((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖ / ((2*n : ℕ) : ℝ)
          + |singularSeriesTruncated (2*n) (Nat.floor (paramP (2*n))) - singularSeries (2*n)|
          + ‖((paramQ (2*n) / Real.pi^2 : ℝ) : ℂ) * FejerSum (2*n)‖ / ((2*n : ℕ) : ℝ)) atTop (nhds 0) := by
    simpa [add_assoc] using (hA_even.add (hB.add hC))
  exact squeeze_zero (by intro n; positivity) hbound hsum

lemma eventually_two_paramP_sq_lt_N :
    ∀ᶠ N : ℕ in atTop, 2 * paramP N * paramP N < (N:ℝ) := by
  have hP : ∀ᶠ N : ℕ in atTop,
      2 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + 0 * Real.log (Real.log (N:ℝ)) ≤ (1/3) * Real.log (N:ℝ) :=
    eventually_quarter_poly_le_linear 2 0 (1/3) (by norm_num) (by norm_num) (by norm_num)
  have hL2 : ∀ᶠ N : ℕ in atTop, (3/2) * Real.log 2 < Real.log (N:ℝ) := by
    have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact hL.eventually (eventually_gt_atTop ((3/2) * Real.log 2))
  filter_upwards [hP, hL2, eventually_ge_atTop 2] with N hP1 hL2' hN2
  have hNne : N ≠ 0 := by omega
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hNne
  have hPdef : paramP N = Real.exp ((Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := rfl
  have hP2 : paramP N * paramP N = Real.exp (2 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := by
    rw [hPdef, ← Real.exp_add]
    congr 1
    ring
  have hNexp : (N:ℝ) = Real.exp (Real.log (N:ℝ)) := (Real.exp_log hNpos).symm
  have hexp : Real.exp (2 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4))
      ≤ Real.exp ((1/3) * Real.log (N:ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith [hP1]
  have hstrict : (2:ℝ) * Real.exp ((1/3) * Real.log (N:ℝ)) < Real.exp (Real.log (N:ℝ)) := by
    have h2 : (2:ℝ) < Real.exp ((2/3) * Real.log (N:ℝ)) := by
      rw [← Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2)]
      nlinarith [hL2']
    have hmul := mul_lt_mul_of_pos_right h2 (Real.exp_pos ((1/3) * Real.log (N:ℝ)))
    have hsum : Real.exp ((2/3) * Real.log (N:ℝ)) * Real.exp ((1/3) * Real.log (N:ℝ)) = Real.exp (Real.log (N:ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (2:ℝ) * Real.exp ((1/3) * Real.log (N:ℝ))
        < Real.exp ((2/3) * Real.log (N:ℝ)) * Real.exp ((1/3) * Real.log (N:ℝ)) := hmul
      _ = Real.exp (Real.log (N:ℝ)) := hsum
  rw [show 2 * paramP N * paramP N = 2 * (paramP N * paramP N) from by ring, hP2]
  conv_rhs => rw [hNexp]
  calc 2 * Real.exp (2 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4))
      ≤ 2 * Real.exp ((1/3) * Real.log (N:ℝ)) := by linarith [hexp]
    _ < Real.exp (Real.log (N:ℝ)) := hstrict

/-- `Cmin(minorArcs N) N = N·𝔖(N) + o(N)` (even N=2n subsequence). -/
lemma Cmin_even_o :
    Tendsto (fun n : ℕ => ‖Cmin (minorArcs (2*n)) (2*n) - (((2*n : ℕ) : ℝ) * singularSeries (2*n) : ℂ)‖ / ((2*n : ℕ) : ℝ)) atTop (nhds 0) := by
  have h2n : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    exact tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by norm_num : 0 < 2)) tendsto_id
  have hA : Tendsto (fun n : ℕ => ‖mainTerm (2*n) - ((2*n : ℕ) : ℂ) * ((singularSeries (2*n) : ℝ) : ℂ)‖ / ((2*n : ℕ) : ℝ)) atTop (nhds 0) := mainTerm_even_o
  have hB : Tendsto (fun n : ℕ => ‖Goldbach.CrossTerm.crossTerm (2*n)‖ / ((2*n : ℕ) : ℝ)) atTop (nhds 0) := Goldbach.CrossTerm.cross_term_isLittleO.comp h2n
  have hC : Tendsto (fun n : ℕ => ‖Goldbach.CrossTerm.EFsqTerm (2*n)‖ / ((2*n : ℕ) : ℝ)) atTop (nhds 0) := Goldbach.CrossTerm.EFsqTerm_isLittleO.comp h2n
  let f : ℕ → ℝ := fun n => ‖Cmin (minorArcs (2*n)) (2*n) - (((2*n : ℕ) : ℝ) * singularSeries (2*n) : ℂ)‖ / ((2*n : ℕ) : ℝ)
  let g : ℕ → ℝ := fun n => ‖mainTerm (2*n) - ((2*n : ℕ) : ℂ) * ((singularSeries (2*n) : ℝ) : ℂ)‖ / ((2*n : ℕ) : ℝ)
      + ‖Goldbach.CrossTerm.crossTerm (2*n)‖ / ((2*n : ℕ) : ℝ) + ‖Goldbach.CrossTerm.EFsqTerm (2*n)‖ / ((2*n : ℕ) : ℝ)
  have hO : Asymptotics.IsBigO atTop f g := by
    refine Asymptotics.IsBigO.of_bound (1:ℝ) ?_
    filter_upwards [h2n.eventually eventually_two_paramP_sq_lt_N, eventually_ge_atTop 1] with n hn hn1
    have h2npos : (0:ℝ) < ((2*n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2*n)
    have hdecomp := Goldbach.CrossTerm.Cmin_majorArcs_decomp_three (2*n) hn
    calc ‖f n‖
        = f n := by rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f]; positivity)]
      _ ≤ g n := by
            dsimp [f, g]
            rw [hdecomp]
            have htri : ‖(mainTerm (2*n) + Goldbach.CrossTerm.crossTerm (2*n) + Goldbach.CrossTerm.EFsqTerm (2*n)) - ((2*n : ℕ) : ℂ) * ((singularSeries (2*n) : ℝ) : ℂ)‖
                ≤ ‖mainTerm (2*n) - ((2*n : ℕ) : ℂ) * ((singularSeries (2*n) : ℝ) : ℂ)‖ + ‖Goldbach.CrossTerm.crossTerm (2*n)‖ + ‖Goldbach.CrossTerm.EFsqTerm (2*n)‖ := by
              calc ‖(mainTerm (2*n) + Goldbach.CrossTerm.crossTerm (2*n) + Goldbach.CrossTerm.EFsqTerm (2*n)) - ((2*n : ℕ) : ℂ) * ((singularSeries (2*n) : ℝ) : ℂ)‖
                  = ‖(mainTerm (2*n) - ((2*n : ℕ) : ℂ) * ((singularSeries (2*n) : ℝ) : ℂ)) + Goldbach.CrossTerm.crossTerm (2*n) + Goldbach.CrossTerm.EFsqTerm (2*n)‖ := by congr 1; ring
                _ ≤ ‖mainTerm (2*n) - ((2*n : ℕ) : ℂ) * ((singularSeries (2*n) : ℝ) : ℂ) + Goldbach.CrossTerm.crossTerm (2*n)‖ + ‖Goldbach.CrossTerm.EFsqTerm (2*n)‖ := norm_add_le _ _
                _ ≤ (‖mainTerm (2*n) - ((2*n : ℕ) : ℂ) * ((singularSeries (2*n) : ℝ) : ℂ)‖ + ‖Goldbach.CrossTerm.crossTerm (2*n)‖) + ‖Goldbach.CrossTerm.EFsqTerm (2*n)‖ := by exact add_le_add_left (norm_add_le _ _) _
                _ = ‖mainTerm (2*n) - ((2*n : ℕ) : ℂ) * ((singularSeries (2*n) : ℝ) : ℂ)‖ + ‖Goldbach.CrossTerm.crossTerm (2*n)‖ + ‖Goldbach.CrossTerm.EFsqTerm (2*n)‖ := by rw [add_assoc]
            calc ‖(mainTerm (2*n) + Goldbach.CrossTerm.crossTerm (2*n) + Goldbach.CrossTerm.EFsqTerm (2*n)) - ((2*n : ℕ) : ℂ) * ((singularSeries (2*n) : ℝ) : ℂ)‖ / ((2*n : ℕ) : ℝ)
                ≤ (‖mainTerm (2*n) - ((2*n : ℕ) : ℂ) * ((singularSeries (2*n) : ℝ) : ℂ)‖ + ‖Goldbach.CrossTerm.crossTerm (2*n)‖ + ‖Goldbach.CrossTerm.EFsqTerm (2*n)‖) / ((2*n : ℕ) : ℝ) := div_le_div_of_nonneg_right htri (le_of_lt h2npos)
              _ = ‖mainTerm (2*n) - ((2*n : ℕ) : ℂ) * ((singularSeries (2*n) : ℝ) : ℂ)‖ / ((2*n : ℕ) : ℝ) + ‖Goldbach.CrossTerm.crossTerm (2*n)‖ / ((2*n : ℕ) : ℝ) + ‖Goldbach.CrossTerm.EFsqTerm (2*n)‖ / ((2*n : ℕ) : ℝ) := by ring
      _ = (1:ℝ) * ‖g n‖ := by rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [g]; positivity)]; ring
  have hg : Tendsto g atTop (nhds 0) := by
    dsimp [g]
    simpa [add_assoc] using (hA.add (hB.add hC))
  have hg_o : Asymptotics.IsLittleO atTop g (fun _ : ℕ => (1:ℝ)) := (Asymptotics.isLittleO_one_iff ℝ).mpr hg
  exact (Asymptotics.isLittleO_one_iff ℝ).mp (hO.trans_isLittleO hg_o)

/-- `Σ_{d|N} μ(d)²/φ(d) = ∏_{p|N} p/(p−1) ≤ C (log log N)^K` for large `N`. -/
lemma sum_muSq_div_phi_le_loglog :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ d ∈ N.divisors, (moebius d)^2 / eulerPhi d) ≤ C * (Real.log (Real.log (N:ℝ)))^K := by
  rcases sum_inv_primeFactors_le_logloglog with ⟨Csum, hCsum, Nsum, hsum⟩
  refine ⟨Real.exp (2 * Csum), Real.exp_pos _, 2 * Csum, by positivity, max (Nsum + 1) 3, ?_⟩
  intro N hN
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N ≠ 0 := by omega
  have hsumN : (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ))
      ≤ Csum * (Real.log (Real.log (Real.log (N:ℝ))) + 1) :=
    hsum N (le_trans (Nat.le_succ Nsum) (le_trans (le_max_left (Nsum + 1) 3) hN))
  rw [sum_muSq_div_phi N hN0]
  have hprod : (∏ p ∈ N.primeFactors, ((p:ℝ) / ((p:ℝ) - 1)))
      ≤ ∏ p ∈ N.primeFactors, Real.exp (2 / (p:ℝ)) := by
    refine Finset.prod_le_prod ?_ ?_
    · intro p hp
      have hpprime := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
      exact div_nonneg (Nat.cast_nonneg p) (by linarith)
    · intro p hp
      have hpprime := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
      have hden : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hppos : (0 : ℝ) < (p : ℝ) := by linarith
      have hsplit : (p:ℝ) / ((p:ℝ) - 1) = 1 + 1 / ((p:ℝ) - 1) := by
        field_simp [ne_of_gt hden]
        ring
      have h1 : 1 + 1 / ((p:ℝ) - 1) ≤ Real.exp (1 / ((p:ℝ) - 1)) := by
        simpa [add_comm] using Real.add_one_le_exp (1 / ((p:ℝ) - 1))
      have h2 : 1 / ((p:ℝ) - 1) ≤ 2 / (p:ℝ) := by
        rw [div_le_div_iff₀ hden hppos]
        linarith
      calc (p:ℝ) / ((p:ℝ) - 1)
          = 1 + 1 / ((p:ℝ) - 1) := hsplit
        _ ≤ Real.exp (1 / ((p:ℝ) - 1)) := h1
        _ ≤ Real.exp (2 / (p:ℝ)) := Real.exp_le_exp.mpr h2
  have hexp : (∏ p ∈ N.primeFactors, Real.exp (2 / (p:ℝ)))
      = Real.exp (∑ p ∈ N.primeFactors, 2 / (p:ℝ)) :=
    (Real.exp_sum N.primeFactors (fun p : ℕ => 2 / (p:ℝ))).symm
  have hsum2 : (∑ p ∈ N.primeFactors, 2 / (p:ℝ)) = 2 * (∑ p ∈ N.primeFactors, (1:ℝ) / (p:ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  have hexp_le : Real.exp (2 * (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ)))
      ≤ Real.exp (2 * (Csum * (Real.log (Real.log (Real.log (N:ℝ))) + 1))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsumN (by norm_num : (0:ℝ) ≤ 2))
  have hLLpos : 0 < Real.log (Real.log (N:ℝ)) := by
    have hlog3 : (1:ℝ) < Real.log 3 := by
      have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
      rw [Real.log_exp] at h
      exact h
    have hlogN : Real.log 3 ≤ Real.log (N:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN3)
    exact Real.log_pos (lt_of_lt_of_le hlog3 hlogN)
  have hfinal : Real.exp (2 * (Csum * (Real.log (Real.log (Real.log (N:ℝ))) + 1)))
      = Real.exp (2 * Csum) * (Real.log (Real.log (N:ℝ)))^(2 * Csum) := by
    have hrpow : Real.exp (2 * Csum * Real.log (Real.log (Real.log (N:ℝ))))
        = (Real.log (Real.log (N:ℝ)))^(2 * Csum) := by
      have h := (Real.rpow_def_of_pos hLLpos (2 * Csum)).symm
      rw [show (2 * Csum * Real.log (Real.log (Real.log (N:ℝ))))
          = (Real.log (Real.log (Real.log (N:ℝ))) * (2 * Csum)) by ring]
      exact h
    calc Real.exp (2 * (Csum * (Real.log (Real.log (Real.log (N:ℝ))) + 1)))
        = Real.exp (2 * Csum * Real.log (Real.log (Real.log (N:ℝ))) + 2 * Csum) := by ring_nf
      _ = Real.exp (2 * Csum * Real.log (Real.log (Real.log (N:ℝ)))) * Real.exp (2 * Csum) := by
          rw [Real.exp_add]
      _ = (Real.log (Real.log (N:ℝ)))^(2 * Csum) * Real.exp (2 * Csum) := by rw [hrpow]
      _ = Real.exp (2 * Csum) * (Real.log (Real.log (N:ℝ)))^(2 * Csum) := by ring
  calc (∏ p ∈ N.primeFactors, ((p:ℝ) / ((p:ℝ) - 1)))
      ≤ ∏ p ∈ N.primeFactors, Real.exp (2 / (p:ℝ)) := hprod
    _ = Real.exp (∑ p ∈ N.primeFactors, 2 / (p:ℝ)) := hexp
    _ = Real.exp (2 * (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ))) := by rw [hsum2]
    _ ≤ Real.exp (2 * (Csum * (Real.log (Real.log (Real.log (N:ℝ))) + 1))) := hexp_le
    _ = Real.exp (2 * Csum) * (Real.log (Real.log (N:ℝ)))^(2 * Csum) := hfinal

/-- Odd `N` has singular series zero (the factor `if 2 ∣ N`). -/
lemma singularSeries_of_odd (N : ℕ) (hodd : ¬ 2 ∣ N) : singularSeries N = 0 := by
  unfold singularSeries
  rw [if_neg hodd, mul_zero]

/-- Odd `N > 0` has singular-series limit zero: the finite ratio in
`singularSeriesLimit_mul_finite` is positive, and the right-hand side vanishes. -/
lemma singularSeriesLimit_of_odd (N : ℕ) (hN : 0 < N) (hodd : ¬ 2 ∣ N) :
    singularSeriesLimit N = 0 := by
  have hmul := singularSeriesLimit_mul_finite N hN
  rw [if_neg hodd, zero_mul] at hmul
  have hpos : 0 < ∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N),
      (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by
    refine Finset.prod_pos ?_
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    have hden : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    have hfrac : 1 / (((p : ℝ) - 1) ^ 2) < 1 := by
      rw [div_lt_one hden]
      have : (1 : ℝ) < (p : ℝ) - 1 := by linarith
      nlinarith
    linarith
  exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hpos)

/-- Truncation error `|𝔖_{≤P}(N) − 𝔖(N)| = o(1)` along odd `N = 2n+1`.
For odd `N`, both `𝔖(N)` and `S(∞)` vanish, so the error is the weighted inner sum,
which `inner_sum_error_le` bounds by `(log log N) / (log N)^{1/4}` times
`Σ μ²/φ ≪ (log log N)^{O(1)}`. -/
lemma truncation_odd_o :
    Tendsto (fun n : ℕ =>
        |singularSeriesTruncated (2 * n + 1) (Nat.floor (paramP (2 * n + 1)))
          - singularSeries (2 * n + 1)|)
      atTop (nhds 0) := by
  rcases inner_sum_error_le with ⟨Cinner, Nin, hCinner, hinner⟩
  rcases sum_muSq_div_phi_le_loglog with ⟨Csig, hCsig, K, -, Nsig, hsig⟩
  set ratio : ℕ → ℝ := fun n =>
    (Real.log (Real.log ((2 * n + 1 : ℕ) : ℝ))) ^ (K + 1)
      / (Real.log ((2 * n + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)
  have hratio : Tendsto ratio atTop (nhds 0) := by
    have hlo := isLittleO_log_rpow_rpow_atTop (s := (1 / 4 : ℝ)) (K + 1) (by norm_num : (0 : ℝ) < 1 / 4)
    have hM : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
      tendsto_atTop_mono
        (fun n => le_trans (Nat.le_mul_of_pos_left n (by norm_num : 0 < 2)) (Nat.le_succ _))
        tendsto_id
    exact hlo.tendsto_div_nhds_zero.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hM))
  set C : ℝ := Cinner * Csig
  have hle : ∀ᶠ n : ℕ in atTop,
      |singularSeriesTruncated (2 * n + 1) (Nat.floor (paramP (2 * n + 1)))
        - singularSeries (2 * n + 1)| ≤ C * ratio n := by
    filter_upwards [eventually_ge_atTop (max Nin Nsig), eventually_ge_atTop 3] with n hn hnge
    set M : ℕ := 2 * n + 1
    have hMin : Nin ≤ M := by
      have h1 : Nin ≤ n := le_trans (le_max_left _ _) hn
      dsimp [M]; omega
    have hMsig : Nsig ≤ M := by
      have h1 : Nsig ≤ n := le_trans (le_max_right _ _) hn
      dsimp [M]; omega
    have hMpos : 0 < M := by dsimp [M]; omega
    have hodd : ¬ 2 ∣ M := by
      dsimp [M]
      omega
    have hS : singularSeries M = 0 := singularSeries_of_odd M hodd
    have hlim : singularSeriesLimit M = 0 := singularSeriesLimit_of_odd M hMpos hodd
    set P : ℕ := Nat.floor (paramP M)
    set w : ℕ → ℝ := fun g => (moebius g)^2 / eulerPhi g
    set I : ℕ → ℝ := fun g =>
      ∑ q ∈ (Finset.range (P / g + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q M),
        moebius q / (eulerPhi q)^2
    set F : Finset ℕ := M.divisors.filter (fun g => g ≤ P)
    set SIG : ℝ := ∑ g ∈ M.divisors, w g
    set LG : ℝ := Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ (1 / 4 : ℝ)
    have hM3 : 3 ≤ M := by dsimp [M]; omega
    have hLpos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hL1 : (1 : ℝ) ≤ Real.log (M : ℝ) := by
      have hlog3N : Real.log 3 ≤ Real.log (M : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hM3)
      exact le_trans (le_of_lt (by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three)) hlog3N
    have hlogLpos : 0 < Real.log (Real.log (M : ℝ)) := Real.log_pos (by
      have : (1 : ℝ) < Real.log (M : ℝ) := lt_of_lt_of_le (by
        have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
        rw [Real.log_exp] at h
        exact h) (Real.log_le_log (by norm_num) (by exact_mod_cast hM3))
      exact this)
    have hw_nonneg : ∀ g, 0 ≤ w g := by
      intro g
      exact div_nonneg (sq_nonneg _) (by unfold eulerPhi; exact_mod_cast (Nat.zero_le (Nat.totient g)))
    have hT : singularSeriesTruncated M P = ∑ g ∈ F, w g * I g := by
      rw [singularSeriesTruncated_decompose M P]
      refine Finset.sum_congr ?_ (fun g _ => rfl)
      ext g
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
      constructor
      · intro hg; exact ⟨⟨hg.2, by omega⟩, by omega⟩
      · intro hg; exact ⟨by omega, hg.1.1⟩
    have hA1 : |∑ g ∈ F, w g * I g| ≤ ∑ g ∈ F, w g * |I g| := by
      calc |∑ g ∈ F, w g * I g| ≤ ∑ g ∈ F, |w g * I g| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ g ∈ F, w g * |I g| := Finset.sum_congr rfl (fun g _ => by
            rw [abs_mul, abs_of_nonneg (hw_nonneg g)])
    have hA2 : (∑ g ∈ F, w g * |I g|) ≤ Cinner * LG * SIG := by
      have h := hinner M hMin
      simp only [hlim, sub_zero, F, w, I, LG, SIG, P, paramP] at h ⊢
      exact h
    have hSIG : SIG ≤ Csig * (Real.log (Real.log (M : ℝ)))^K := by
      simpa [SIG, w] using hsig M hMsig
    have hrpow : (Real.log (Real.log (M : ℝ)))^K * Real.log (Real.log (M : ℝ))
        = (Real.log (Real.log (M : ℝ)))^(K + 1) := by
      calc (Real.log (Real.log (M : ℝ)))^K * Real.log (Real.log (M : ℝ))
          = (Real.log (Real.log (M : ℝ)))^K * (Real.log (Real.log (M : ℝ)))^1 := by
            congr 1; exact (Real.rpow_one _).symm
        _ = (Real.log (Real.log (M : ℝ)))^(K + 1) := (Real.rpow_add hlogLpos K 1).symm
    have hLG : Cinner * LG * (Csig * (Real.log (Real.log (M : ℝ)))^K) = C * ratio n := by
      dsimp [C, LG, ratio, M]
      calc Cinner * (Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ (1 / 4 : ℝ))
              * (Csig * (Real.log (Real.log (M : ℝ)))^K)
          = Cinner * Csig * ((Real.log (Real.log (M : ℝ)))^K * Real.log (Real.log (M : ℝ)))
              / (Real.log (M : ℝ)) ^ (1 / 4 : ℝ) := by ring
        _ = Cinner * Csig * (Real.log (Real.log (M : ℝ)))^(K + 1)
              / (Real.log (M : ℝ)) ^ (1 / 4 : ℝ) := by rw [hrpow]
        _ = (Cinner * Csig) * ((Real.log (Real.log ((2 * n + 1 : ℕ) : ℝ)))^(K + 1)
              / (Real.log ((2 * n + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) := by
            dsimp [M]; ring
    have hbound : |singularSeriesTruncated M P| ≤ C * ratio n := by
      calc |singularSeriesTruncated M P|
          = |∑ g ∈ F, w g * I g| := by rw [hT]
        _ ≤ ∑ g ∈ F, w g * |I g| := hA1
        _ ≤ Cinner * LG * SIG := hA2
        _ ≤ Cinner * LG * (Csig * (Real.log (Real.log (M : ℝ)))^K) := by
            exact mul_le_mul_of_nonneg_left hSIG (by positivity)
        _ = C * ratio n := hLG
    simpa [M, P, hS, paramP] using hbound
  have hnn : ∀ᶠ n : ℕ in atTop, 0 ≤
      |singularSeriesTruncated (2 * n + 1) (Nat.floor (paramP (2 * n + 1)))
        - singularSeries (2 * n + 1)| :=
    Eventually.of_forall (fun _ => abs_nonneg _)
  have hCtend : Tendsto (fun n : ℕ => C * ratio n) atTop (nhds 0) := by
    simpa [mul_comm] using hratio.const_mul C
  exact squeeze_zero' hnn hle hCtend

/-- Truncation error `|𝔖_{≤P}(N) − 𝔖(N)| → 0` for every `N`, by the even and odd subsequences. -/
lemma truncation_all_o :
    Tendsto (fun N : ℕ =>
        |singularSeriesTruncated N (Nat.floor (paramP N)) - singularSeries N|)
      atTop (nhds 0) := by
  have he := truncation_even_o
  have ho := truncation_odd_o
  rw [Metric.tendsto_atTop] at he ho ⊢
  intro ε hε
  obtain ⟨Ne, hNe⟩ := he ε hε
  obtain ⟨No, hNo⟩ := ho ε hε
  refine ⟨max (2 * Ne) (2 * No + 1), ?_⟩
  intro N hN
  by_cases h : Even N
  · obtain ⟨k, hk⟩ := h
    have hk2 : N = 2 * k := by omega
    have hkge : Ne ≤ k := by
      have : 2 * Ne ≤ N := le_trans (le_max_left _ _) hN
      omega
    simpa [hk2] using hNe k hkge
  · have hodd : Odd N := Nat.not_even_iff_odd.mp h
    obtain ⟨k, hk⟩ := hodd
    have hk2 : N = 2 * k + 1 := by omega
    have hkge : No ≤ k := by
      have : 2 * No + 1 ≤ N := le_trans (le_max_right _ _) hN
      omega
    simpa [hk2] using hNo k hkge

theorem _root_.Goldbach.VminMajor.Vmin_kernel_remainder_o :
    Tendsto (fun N : ℕ =>
        ‖_root_.Goldbach.VminMajor.kernelDefect N
            + _root_.Goldbach.VminMajor.Vremainder N‖
          / ((N : ℝ) / (logN N) ^ 2))
      atTop (nhds 0) := by
  have hk := kernelDefect_o
  have hr := _root_.Goldbach.VminMajor.Vremainder_o
  have hle : ∀ᶠ N : ℕ in atTop,
      ‖_root_.Goldbach.VminMajor.kernelDefect N
          + _root_.Goldbach.VminMajor.Vremainder N‖
        / ((N : ℝ) / (logN N) ^ 2)
        ≤ ‖_root_.Goldbach.VminMajor.kernelDefect N‖ / ((N : ℝ) / (logN N) ^ 2)
          + ‖_root_.Goldbach.VminMajor.Vremainder N‖ / ((N : ℝ) / (logN N) ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hden : (0 : ℝ) ≤ (N : ℝ) / (logN N) ^ 2 := by
      have hL : (0 : ℝ) < logN N := by
        unfold logN
        exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      positivity
    exact le_trans
      (div_le_div_of_nonneg_right
        (norm_add_le (_root_.Goldbach.VminMajor.kernelDefect N)
          (_root_.Goldbach.VminMajor.Vremainder N)) hden)
      (le_of_eq (add_div _ _ _))
  have hadd := hk.add hr
  rw [zero_add] at hadd
  have hnn : ∀ᶠ N : ℕ in atTop, (0 : ℝ) ≤
      ‖_root_.Goldbach.VminMajor.kernelDefect N
          + _root_.Goldbach.VminMajor.Vremainder N‖
        / ((N : ℝ) / (logN N) ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hL : (0 : ℝ) < logN N := by
      unfold logN
      exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hadd hnn hle

end Goldbach.MainTermSharp

/-- **Original Theorem 12.2**: `V_𝔐 = 𝔖(N)·N/L² + o(N/L²)`.

The major-arc integral splits as `𝔖_{≤P}(N)·N/L² + kernelDefect + remainder`
(`Vmin_sub_trunc_eq`). The truncated series converges to `𝔖(N)`
(`truncation_all_o`). The kernel defect and the `R_S` / `E_F` remainders are
`o(N/L²)` by `Vmin_kernel_remainder_o`. -/
theorem Vmin_major_arc :
    Filter.Tendsto (fun N : ℕ =>
        (‖Vmin (minorArcs N) N - (singularSeries N * (N : ℝ) / (logN N)^2)‖ : ℝ)
          / ((N : ℝ) / (logN N)^2))
      Filter.atTop (nhds 0) := by
  have hker := Goldbach.VminMajor.Vmin_kernel_remainder_o
  have htrunc := Goldbach.MainTermSharp.truncation_all_o
  have hsep := Goldbach.MainTermSharp.eventually_two_paramP_sq_lt_N
  let f : ℕ → ℝ := fun N =>
    (‖Vmin (minorArcs N) N - (singularSeries N * (N : ℝ) / (logN N)^2)‖ : ℝ)
      / ((N : ℝ) / (logN N)^2)
  let g : ℕ → ℝ := fun N =>
    ‖Goldbach.VminMajor.kernelDefect N + Goldbach.VminMajor.Vremainder N‖
        / ((N : ℝ) / (logN N)^2)
      + |singularSeriesTruncated N (Nat.floor (paramP N)) - singularSeries N|
  have hle : ∀ᶠ N : ℕ in atTop, f N ≤ g N := by
    filter_upwards [hsep, eventually_ge_atTop 3] with N hstrict hN3
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : (0 : ℝ) < logN N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hden : (0 : ℝ) < (N : ℝ) / (logN N) ^ 2 := by positivity
    set trunc : ℝ := singularSeriesTruncated N (Nat.floor (paramP N))
    set mainR : ℝ := (N : ℝ) / (logN N) ^ 2
    have hsub := Goldbach.VminMajor.Vmin_sub_trunc_eq N hstrict
    have hsplit : Vmin (minorArcs N) N - ((singularSeries N * mainR : ℝ) : ℂ)
        = (Goldbach.VminMajor.kernelDefect N + Goldbach.VminMajor.Vremainder N)
          + (((trunc - singularSeries N) * mainR : ℝ) : ℂ) := by
      have hdiff : (trunc * mainR - singularSeries N * mainR : ℝ) = (trunc - singularSeries N) * mainR := by
        ring
      calc Vmin (minorArcs N) N - ((singularSeries N * mainR : ℝ) : ℂ)
          = (Vmin (minorArcs N) N - ((trunc * mainR : ℝ) : ℂ))
              + (((trunc - singularSeries N) * mainR : ℝ) : ℂ) := by
            rw [← hdiff]
            push_cast
            ring
        _ = (Goldbach.VminMajor.kernelDefect N + Goldbach.VminMajor.Vremainder N)
              + (((trunc - singularSeries N) * mainR : ℝ) : ℂ) := by
            have hmain : ((trunc * mainR : ℝ) : ℂ)
                = ((singularSeriesTruncated N (Nat.floor (paramP N)) * (N : ℝ) / (logN N) ^ 2 : ℝ) : ℂ) := by
              dsimp [trunc, mainR]
              push_cast
              ring
            rw [hmain, hsub]
    have htri : ‖Vmin (minorArcs N) N - ((singularSeries N * mainR : ℝ) : ℂ)‖
        ≤ ‖Goldbach.VminMajor.kernelDefect N + Goldbach.VminMajor.Vremainder N‖
          + ‖(((trunc - singularSeries N) * mainR : ℝ) : ℂ)‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    have hreal : ‖(((trunc - singularSeries N) * mainR : ℝ) : ℂ)‖
        = |(trunc - singularSeries N) * mainR| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have habs : |(trunc - singularSeries N) * mainR|
        = |trunc - singularSeries N| * mainR := by
      rw [abs_mul, abs_of_pos hden]
    dsimp [f, g]
    rw [show (N : ℝ) / (logN N) ^ 2 = mainR from rfl]
    have hform : ‖Vmin (minorArcs N) N - (singularSeries N * (N : ℝ) / (logN N) ^ 2)‖
        = ‖Vmin (minorArcs N) N - ((singularSeries N * mainR : ℝ) : ℂ)‖ := by
      congr 1
      dsimp [mainR]
      push_cast
      ring
    calc ‖Vmin (minorArcs N) N - (singularSeries N * (N : ℝ) / (logN N) ^ 2)‖ / mainR
        ≤ (‖Goldbach.VminMajor.kernelDefect N + Goldbach.VminMajor.Vremainder N‖
            + ‖(((trunc - singularSeries N) * mainR : ℝ) : ℂ)‖) / mainR := by
          rw [hform]
          gcongr
      _ = (‖Goldbach.VminMajor.kernelDefect N + Goldbach.VminMajor.Vremainder N‖
            + |trunc - singularSeries N| * mainR) / mainR := by
          rw [hreal, habs]
      _ = ‖Goldbach.VminMajor.kernelDefect N + Goldbach.VminMajor.Vremainder N‖ / mainR
            + |trunc - singularSeries N| := by field_simp [ne_of_gt hden]
  have hg : Tendsto g atTop (nhds 0) := by
    dsimp [g]
    simpa using hker.add htrunc
  have hf0 : ∀ᶠ N : ℕ in atTop, 0 ≤ f N :=
    Eventually.of_forall (fun N => by
      dsimp [f]
      exact div_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
  exact squeeze_zero' hf0 hle hg


/-- Lemma 3 (pointwise bound in ε form): the core estimate of the original (12.9).
For every `ε > 0`, for sufficiently large even `N`, `‖I_𝔐 − 𝔖N/L‖ ≤ ε·(𝔖N/L)`. -/
lemma Imin_rel_bound_eventually (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ N : ℕ in (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}),
      ‖Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)‖
        ≤ eps * (singularSeries N * (N:ℝ) / logN N) := by
  have hTPC : (0:ℝ) < twinPrimeConst := twin_prime_constant_pos
  have h2C : (0:ℝ) < 2 * twinPrimeConst := by linarith

  have hB : Tendsto (fun N : ℕ => ‖Vmin (minorArcs N) N - ((singularSeries N * (N:ℝ) / (logN N)^2 : ℝ) : ℂ)‖ / ((N:ℝ)/(logN N)^2)) Filter.atTop (nhds 0) := by
    simpa using Vmin_major_arc
  have hL : Tendsto (fun N : ℕ => logN N) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun N : ℕ => (logN N)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hL
  have hAe : ∀ᶠ N : ℕ in Filter.atTop,
      Even N → ‖Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)‖ / (N:ℝ) ≤ eps * 2 * twinPrimeConst / 3 := by
    have hC : ∀ᶠ n : ℕ in Filter.atTop,
        ‖Cmin (minorArcs (2*n)) (2*n) - (((2*n:ℕ):ℝ) * singularSeries (2*n) : ℂ)‖ / ((2*n:ℕ):ℝ) ≤ eps * 2 * twinPrimeConst / 3 :=
      Goldbach.MainTermSharp.Cmin_even_o.eventually (eventually_le_nhds (by positivity : (0:ℝ) < eps * 2 * twinPrimeConst / 3))
    rw [Filter.eventually_atTop] at hC ⊢
    obtain ⟨M, hM⟩ := hC
    refine ⟨2*M, fun N hN hEven => ?_⟩
    obtain ⟨k, hk⟩ := hEven
    have hk2 : N = 2*k := by omega
    rw [hk2]
    have hEq : (↑(↑(2*k) * singularSeries (2*k)) : ℂ) = (↑↑(2*k) * ↑(singularSeries (2*k))) := by
      push_cast
      ring
    rw [hEq]
    exact hM k (by omega)
  have hBe : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Vmin (minorArcs N) N - ((singularSeries N * (N:ℝ) / (logN N)^2 : ℝ) : ℂ)‖ / ((N:ℝ)/(logN N)^2) ≤ eps * 2 * twinPrimeConst / 3 :=
    hB.eventually (eventually_le_nhds (by positivity : (0:ℝ) < eps * 2 * twinPrimeConst / 3))
  have h3e : ∀ᶠ N : ℕ in Filter.atTop, (logN N)⁻¹ ≤ eps / 3 :=
    h3.eventually (eventually_le_nhds (by positivity : (0:ℝ) < eps / 3))
  rw [Filter.eventually_inf_principal]
  filter_upwards [hAe, hBe, h3e, Filter.eventually_ge_atTop 3] with N hAN hBN h3N hN hev
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hLpos : 0 < logN N := Real.log_pos hN1
  have hL1 : (1:ℝ) ≤ logN N := by
    have hlog3 : (1:ℝ) ≤ Real.log 3 := by
      have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
      rwa [Real.log_exp] at h
    have h3' : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    calc (1:ℝ) ≤ Real.log 3 := hlog3
      _ ≤ Real.log (N:ℝ) := Real.log_le_log (by norm_num) h3'
  have hS : 2 * twinPrimeConst ≤ singularSeries N := singularSeries_ge_two_C2' N hev
  have hSpos : 0 < singularSeries N := lt_of_lt_of_le (by linarith) hS
  -- upper bound for the numerator
  have hupper : ‖Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)‖
      ≤ ‖Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)‖ / logN N
        + ‖Vmin (minorArcs N) N - ((singularSeries N * (N:ℝ) / (logN N)^2 : ℝ) : ℂ)‖
        + singularSeries N * (N:ℝ) / (logN N)^2 := by
    rw [Imin_sub_main_decomp N (by omega : 1 < N)]
    have h1 := norm_add_le ((Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)) / (logN N : ℂ)
        + (Vmin (minorArcs N) N - ((singularSeries N * (N:ℝ) / (logN N)^2 : ℝ) : ℂ)))
      ((singularSeries N : ℂ) * (N:ℂ) / (logN N : ℂ)^2)
    have h2 := norm_add_le ((Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)) / (logN N : ℂ))
      (Vmin (minorArcs N) N - ((singularSeries N * (N:ℝ) / (logN N)^2 : ℝ) : ℂ))
    have hdiv : ‖(Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)) / (logN N : ℂ)‖
        = ‖Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)‖ / logN N := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
    have hlast : ‖((singularSeries N : ℂ) * (N:ℂ) / (logN N : ℂ)^2)‖
        = singularSeries N * (N:ℝ) / (logN N)^2 := by
      rw [norm_div, norm_mul, norm_pow]
      simp only [Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
      rw [abs_of_pos hSpos, abs_of_pos hLpos]
    linarith [h1, h2, hdiv, hlast]
  -- t1
  have t1 : ‖Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)‖ / logN N
      ≤ eps / 3 * (singularSeries N * (N:ℝ) / logN N) := by
    have h := hAN hev
    rw [div_le_iff₀ hNpos] at h
    have hcoef : eps * 2 * twinPrimeConst / 3 ≤ eps / 3 * singularSeries N := by
      nlinarith [hS, heps]
    calc ‖Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)‖ / logN N
        ≤ (eps * 2 * twinPrimeConst / 3 * (N:ℝ)) / logN N :=
          div_le_div_of_nonneg_right h hLpos.le
      _ = eps * 2 * twinPrimeConst / 3 * ((N:ℝ) / logN N) := by ring
      _ ≤ eps / 3 * singularSeries N * ((N:ℝ) / logN N) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = eps / 3 * (singularSeries N * (N:ℝ) / logN N) := by ring
  -- t2
  have t2 : ‖Vmin (minorArcs N) N - ((singularSeries N * (N:ℝ) / (logN N)^2 : ℝ) : ℂ)‖
      ≤ eps / 3 * (singularSeries N * (N:ℝ) / logN N) := by
    have h := hBN
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (N:ℝ) / (logN N)^2)] at h
    have hcore : eps * 2 * twinPrimeConst / 3 * ((N:ℝ) / (logN N)^2)
        ≤ eps / 3 * (singularSeries N * (N:ℝ) / logN N) := by
      have hcoe : eps * 2 * twinPrimeConst / 3 * ((N:ℝ) / (logN N)^2)
          = eps / 3 * ((N:ℝ) / logN N) * (2 * twinPrimeConst / logN N) := by
        field_simp
      rw [hcoe]
      have h2 : 2 * twinPrimeConst / logN N ≤ singularSeries N := by
        rw [div_le_iff₀ hLpos]
        nlinarith [hS, hL1]
      have h0 : (0:ℝ) ≤ eps / 3 * ((N:ℝ) / logN N) := by positivity
      calc eps / 3 * ((N:ℝ) / logN N) * (2 * twinPrimeConst / logN N)
          ≤ eps / 3 * ((N:ℝ) / logN N) * singularSeries N :=
            mul_le_mul_of_nonneg_left h2 h0
        _ = eps / 3 * (singularSeries N * (N:ℝ) / logN N) := by ring
    linarith [h, hcore]
  -- t3
  have t3 : singularSeries N * (N:ℝ) / (logN N)^2
      ≤ eps / 3 * (singularSeries N * (N:ℝ) / logN N) := by
    have hkey : singularSeries N * (N:ℝ) / (logN N)^2
        = (singularSeries N * (N:ℝ) / logN N) * (logN N)⁻¹ := by
      field_simp
    rw [hkey]
    have h0 : (0:ℝ) ≤ singularSeries N * (N:ℝ) / logN N := by positivity
    calc (singularSeries N * (N:ℝ) / logN N) * (logN N)⁻¹
        ≤ (singularSeries N * (N:ℝ) / logN N) * (eps / 3) :=
          mul_le_mul_of_nonneg_left h3N h0
      _ = eps / 3 * (singularSeries N * (N:ℝ) / logN N) := by ring
  -- merge: the three terms ≤ eps·M
  calc ‖Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)‖
      ≤ ‖Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)‖ / logN N
          + ‖Vmin (minorArcs N) N - ((singularSeries N * (N:ℝ) / (logN N)^2 : ℝ) : ℂ)‖
          + singularSeries N * (N:ℝ) / (logN N)^2 := hupper
    _ ≤ eps / 3 * (singularSeries N * (N:ℝ) / logN N)
          + eps / 3 * (singularSeries N * (N:ℝ) / logN N)
          + eps / 3 * (singularSeries N * (N:ℝ) / logN N) := by linarith [t1, t2, t3]
    _ = eps * (singularSeries N * (N:ℝ) / logN N) := by ring

/-- **Original Theorem 12.3 (equation 12.9)**: `I_𝔐 = (𝔖(N)N/L)(1+o(1))` (even `N`). -/
theorem Imin_major_arc :
    (fun N : ℕ => Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ))
      =o[Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}]
      (fun N : ℕ => ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hbase : ∀ᶠ N : ℕ in (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}), 3 ≤ N ∧ Even N := by
    rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN hEv
    exact ⟨hN, hEv⟩
  filter_upwards [Imin_rel_bound_eventually c hc, hbase] with N hbound hb
  obtain ⟨h3N, hev⟩ := hb
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hLpos : 0 < logN N := Real.log_pos hN1
  have hS : 2 * twinPrimeConst ≤ singularSeries N := singularSeries_ge_two_C2' N hev
  have hSpos : 0 < singularSeries N := lt_of_lt_of_le (by have := twin_prime_constant_pos; linarith) hS
  have hden : ‖((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)‖
      = singularSeries N * (N:ℝ) / logN N := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul]
    have h1 : |(N:ℝ)| = (N:ℝ) := abs_of_pos hNpos
    have h2 : |logN N| = logN N := abs_of_pos hLpos
    have h3 : |singularSeries N| = singularSeries N := abs_of_pos hSpos
    rw [h1, h2, h3]
  rw [hden]
  exact hbound


