import Q484.Smooth.SimplexMass
namespace Q484.Signed.Direct
open Q484.Smooth MvPolynomial
noncomputable section
variable {V A F I : Type} [Field F] (φ : F →+* ℂ)

def psiPolyMass (p : MvPolynomial V (MvPolynomial A F)) : ℝ :=
  ∑ t ∈ p.support, simplexMass (MvPolynomial.map φ (p.coeff t))

def psiLayerMass (P : PowerSeries (MvPolynomial V (MvPolynomial A F))) (h : ℕ) : ℝ :=
  psiPolyMass φ (PowerSeries.coeff h P)

theorem psiPolyMass_nonneg (p : MvPolynomial V (MvPolynomial A F)) :
    0 ≤ psiPolyMass φ p := Finset.sum_nonneg fun _ _ => simplexMass_nonneg _

theorem psiPolyMass_partial (p : MvPolynomial V (MvPolynomial A F)) (s : Finset (V →₀ ℕ)) :
    (∑ t ∈ s, simplexMass (MvPolynomial.map φ (p.coeff t))) ≤ psiPolyMass φ p := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (show s ⊆ s ∪ p.support from Finset.subset_union_left)
    (f := fun t => simplexMass (MvPolynomial.map φ (p.coeff t)))
    (fun _ _ _ => simplexMass_nonneg _)
  refine h.trans (le_of_eq ?_)
  symm
  exact Finset.sum_subset Finset.subset_union_right fun t _ ht =>
    by simp [notMem_support_iff.mp ht, simplexMass]

theorem psiPolyMass_add (p q : MvPolynomial V (MvPolynomial A F)) :
    psiPolyMass φ (p+q) ≤ psiPolyMass φ p + psiPolyMass φ q := by
  unfold psiPolyMass
  simp only [MvPolynomial.coeff_add,map_add]
  refine (Finset.sum_le_sum fun t _ => simplexMass_add
    (MvPolynomial.map φ (p.coeff t)) (MvPolynomial.map φ (q.coeff t))).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (psiPolyMass_partial φ p _) (psiPolyMass_partial φ q _)

theorem psiPolyMass_sum (s : Finset I) (f : I → MvPolynomial V (MvPolynomial A F)) :
    psiPolyMass φ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, psiPolyMass φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psiPolyMass]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (psiPolyMass_add φ _ _).trans (add_le_add le_rfl ih)

theorem psiPolyMass_monomial (d : V →₀ ℕ) (c : MvPolynomial A F) :
    psiPolyMass φ (monomial d c) ≤ simplexMass (MvPolynomial.map φ c) := by
  classical
  unfold psiPolyMass
  rw [Finset.sum_eq_single d]
  · simp
  · intro b _ hb
    simp [coeff_monomial, hb, Ne.symm hb, simplexMass]
  · intro hd
    simp [notMem_support_iff.mp hd, simplexMass]

theorem psiPolyMass_mul (p q : MvPolynomial V (MvPolynomial A F)) :
    psiPolyMass φ (p*q) ≤ psiPolyMass φ p * psiPolyMass φ q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  refine (psiPolyMass_sum φ _ _).trans ?_
  conv_rhs => unfold psiPolyMass; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (psiPolyMass_sum φ _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [monomial_mul_monomial]
  refine (psiPolyMass_monomial φ _ _).trans ?_
  rw [map_mul]
  exact simplexMass_mul _ _

variable (P Q : PowerSeries (MvPolynomial V (MvPolynomial A F)))

theorem psiLayerMass_nonneg (h : ℕ) : 0 ≤ psiLayerMass φ P h := psiPolyMass_nonneg φ _

theorem psiLayerMass_add (h : ℕ) :
    psiLayerMass φ (P+Q) h ≤ psiLayerMass φ P h + psiLayerMass φ Q h := by
  unfold psiLayerMass
  rw [map_add]
  exact psiPolyMass_add φ _ _

theorem psiLayerMass_sum (s : Finset I) (f : I → PowerSeries (MvPolynomial V (MvPolynomial A F)))
    (h : ℕ) : psiLayerMass φ (∑ i ∈ s, f i) h ≤ ∑ i ∈ s, psiLayerMass φ (f i) h := by
  unfold psiLayerMass
  rw [map_sum]
  exact psiPolyMass_sum φ _ _

theorem psiLayerMass_mul (h : ℕ) :
    psiLayerMass φ (P*Q) h ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal h,
      psiLayerMass φ P ij.1 * psiLayerMass φ Q ij.2 := by
  unfold psiLayerMass
  rw [PowerSeries.coeff_mul]
  exact (psiPolyMass_sum φ _ _).trans (Finset.sum_le_sum fun ij _ => psiPolyMass_mul φ _ _)

theorem psiLayerMass_C_mul (p : MvPolynomial V (MvPolynomial A F))
    (S : PowerSeries (MvPolynomial V (MvPolynomial A F))) (h : ℕ) :
    psiLayerMass φ (PowerSeries.C p * S) h ≤ psiPolyMass φ p * psiLayerMass φ S h := by
  unfold psiLayerMass
  rw [PowerSeries.coeff_C_mul]
  exact psiPolyMass_mul φ _ _

#print axioms psiLayerMass_mul
#print axioms psiLayerMass_add
end
end Q484.Signed.Direct

