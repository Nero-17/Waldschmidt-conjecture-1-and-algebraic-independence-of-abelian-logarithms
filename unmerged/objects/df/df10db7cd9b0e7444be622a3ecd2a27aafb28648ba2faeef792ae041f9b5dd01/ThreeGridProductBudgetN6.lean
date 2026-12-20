import Q484.MixedSlots.ThreeGridDerivativeBudgetN6
namespace Q484.ChartPhysical
open Q484.Readout Q484.Smooth Q484.Local Q484.PositiveSection MvPolynomial
set_option maxHeartbeats 3200000
theorem threeGridProductBudgetN6 {I σ F α : Type} [Fintype I] [Field F]
    (τ : F →+* ℂ) (s : I → Finset α) (p : I → α → MvPolynomial σ F)
    (c : I → α → F) (D : I → ℕ) (W : ℝ) (hw : 0 ≤ W) (B : I → ℝ)
    (hp : ∀ i, ∀ a ∈ s i, (p i a).totalDegree ≤ D i ∧
      (∑ j ∈ (p i a).support, ‖τ ((p i a).coeff j)‖) * W^(D i) ≤ B i) :
    let P := ∏ i, ∑ a ∈ s i, C (c i a) * p i a
    P.totalDegree ≤ ∑ i, D i ∧
    (∑ j ∈ P.support, ‖τ (P.coeff j)‖) * W^(∑ i, D i) ≤
      ∏ i, ∑ a ∈ s i, ‖τ (c i a)‖ * B i := by
  classical
  intro P
  constructor
  · refine (totalDegree_finsetProd ..).trans (Finset.sum_le_sum ?_)
    intro i _
    apply totalDegree_finsetSum_le
    intro a ha
    exact (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact (hp i a ha).1)
  have mass (q : MvPolynomial σ F) :
      simplexMass (MvPolynomial.map τ q) = ∑ j ∈ q.support, ‖τ (q.coeff j)‖ := by
    simp only [simplexMass,support_map_of_injective q τ.injective,coeff_map]
  rw [← mass]
  unfold P
  rw [map_prod,← Finset.prod_pow_eq_pow_sum]
  refine (mul_le_mul_of_nonneg_right (simplexMass_prod _ _) (by positivity)).trans ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (simplexMass_nonneg _) (by positivity)) ?_
  intro i _
  rw [map_sum]
  refine (mul_le_mul_of_nonneg_right (simplexMass_sum _ _) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [map_mul,map_C]
  refine (mul_le_mul_of_nonneg_right ((simplexMass_mul _ _).trans
    (mul_le_mul_of_nonneg_right (simplexMass_C _) (simplexMass_nonneg _))) (by positivity)).trans ?_
  rw [mul_assoc,mass]
  exact mul_le_mul_of_nonneg_left (hp i a ha).2 (norm_nonneg _)
#print axioms threeGridProductBudgetN6
end Q484.ChartPhysical
