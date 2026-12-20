import Mathlib

namespace Q484.JointCrystal

theorem pairOrbitMassSumN7 {I : Type} (s : Finset I) (c e : I → ℂ)
    {mass ε : ℝ} (hε : 0 ≤ ε) (hc : ∑ i ∈ s, ‖c i‖ ≤ mass)
    (he : ∀ i ∈ s, ‖e i‖ ≤ ε) :
    ‖∑ i ∈ s, c i * e i‖ ≤ mass * ε := by
  calc
    _ ≤ ∑ i ∈ s, ‖c i * e i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ‖c i‖ * ε := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (he i hi) (norm_nonneg _)
    _ = (∑ i ∈ s, ‖c i‖) * ε := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hε

theorem pairOrbitMassN7 {I X Y : Type} (s : Finset I) (c : I → ℂ)
    (E : I → Matrix X Y ℂ) {mass ε : ℝ} (hε : 0 ≤ ε)
    (hc : ∑ i ∈ s, ‖c i‖ ≤ mass) (he : ∀ i ∈ s, ∀ x y, ‖E i x y‖ ≤ ε) :
    ∀ x y, ‖(∑ i ∈ s, c i • E i) x y‖ ≤ mass * ε := by
  intro x y
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
    pairOrbitMassSumN7 s c (fun i => E i x y) hε hc (fun i hi => he i hi x y)

#print axioms pairOrbitMassSumN7
#print axioms pairOrbitMassN7
end Q484.JointCrystal
