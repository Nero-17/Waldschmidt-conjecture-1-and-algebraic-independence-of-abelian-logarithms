import JKTowerSection

namespace Q484.HeightGrid
open scoped Classical

theorem singleTowerReceiverUnion {W G : Type} [Fintype G]
    (r : ℝ) (chart : Finset G) (bad : W → Finset G) (valid : W → G → Prop)
    (budget : ∀ v, (chart.card + ((bad v) \ chart).card) * ⌊r⌋₊^40 ≤ Fintype.card G)
    (outside : ∀ v y, y ∉ chart → y ∉ bad v → valid v y) :
    ∀ v, ∃ exc : Finset G, chart ⊆ exc ∧
      exc.card * ⌊r⌋₊^40 ≤ Fintype.card G ∧ ∀ y ∉ exc, valid v y := by
  classical
  intro v
  refine ⟨chart ∪ (bad v \ chart), Finset.subset_union_left, ?_, ?_⟩
  · exact (Nat.mul_le_mul_right _ (Finset.card_union_le _ _)).trans (budget v)
  · intro y hy
    have hchart : y ∉ chart := fun h => hy (Finset.mem_union.mpr (Or.inl h))
    exact outside v y hchart fun h =>
      hy (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨h, hchart⟩)))

#print axioms singleTowerReceiverUnion
end Q484.HeightGrid
