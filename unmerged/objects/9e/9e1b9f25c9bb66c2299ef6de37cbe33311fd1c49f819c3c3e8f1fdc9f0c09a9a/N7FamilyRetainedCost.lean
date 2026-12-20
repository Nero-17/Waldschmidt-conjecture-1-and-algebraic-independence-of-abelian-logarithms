import Q484.HeightFull.N7FamilyRetainedEquiv
namespace Q484.HeightFull
open scoped BigOperators

theorem n7FamilyRetainedCost
    {G V : Type} [Fintype G] [DecidableEq G]
    (left right bad : Finset G) (addr₁ addr₂ : Equiv.Perm G)
    (eRows : {x // x ∈ left ∧ addr₁ x ∉ bad} ≃
      {z // z ∈ right ∧ addr₂ z ∉ bad})
    (same : ∀ x, addr₂ (eRows x).val = addr₁ x.val)
    (cost : V → G → ℝ) (bound : V → ℝ)
    (upper : ∀ v, (∑ x : {x // x ∈ left ∧ addr₁ x ∉ bad},
      cost v (addr₁ x.val)) ≤ bound v) :
    ∀ v, (∑ x : {x // x ∈ left ∧ addr₁ x ∉ bad},
      cost v (addr₁ x.val)) =
      (∑ z : {z // z ∈ right ∧ addr₂ z ∉ bad},
        cost v (addr₂ z.val)) ∧
      (∑ z : {z // z ∈ right ∧ addr₂ z ∉ bad},
        cost v (addr₂ z.val)) ≤ bound v := by
  intro v
  have eq := eRows.sum_comp
    (fun z : {z // z ∈ right ∧ addr₂ z ∉ bad} => cost v (addr₂ z.val))
  simp only [same] at eq
  exact ⟨eq,eq ▸ upper v⟩

theorem n7FixedFamilyWeightedAverage
    {Place Row : Type*} [DecidableEq Row]
    (places : Finset Place) (family deleted : Finset Row)
    (weight : Place → ℝ) (cost : Place → Row → ℝ)
    (bound : ℝ) (error : Place → ℝ)
    (nonneg : ∀ v ∈ places, 0 ≤ weight v)
    (total : ∑ v ∈ places, weight v = 1)
    (localBound : ∀ v ∈ places,
      (∑ i ∈ family \ deleted, cost v i) /
          ((family \ deleted).card : ℝ) ≤ bound + error v) :
    (∑ i ∈ family \ deleted, ∑ v ∈ places, weight v * cost v i) /
        ((family \ deleted).card : ℝ) ≤
      bound + ∑ v ∈ places, weight v * error v := by
  rw [Finset.sum_comm, Finset.sum_div]
  calc
    _ ≤ ∑ v ∈ places, weight v * (bound + error v) := by
      apply Finset.sum_le_sum
      intro v hv
      rw [← Finset.mul_sum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (localBound v hv) (nonneg v hv)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul]
#print axioms n7FamilyRetainedCost
#print axioms n7FixedFamilyWeightedAverage
end Q484.HeightFull
