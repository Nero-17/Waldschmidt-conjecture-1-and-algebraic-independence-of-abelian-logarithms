import JAATorCompact

open MeasureTheory
namespace Q484.Local

theorem fwTwoTubeMass {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (S T : Set X) {a b C D t : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (ht : 0 < t) (ht1 : t ≤ 1)
    (hS : (μ S).toReal ≤ C * t ^ a) (hT : (μ T).toReal ≤ D * t ^ b) :
    (μ (S ∪ T)).toReal ≤ (C + D) * t ^ min a b := by
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ S, measure_ne_top μ T⟩)
    (measure_union_le S T)
  rw [ENNReal.toReal_add (measure_ne_top μ S) (measure_ne_top μ T)] at h
  rw [add_mul]
  exact h.trans (add_le_add
    (hS.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht ht1 (min_le_left a b)) hC))
    (hT.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht ht1 (min_le_right a b)) hD)))

-- Line 866. Each section has its own open charts and local powers.
theorem fwTwoSectionCompactRate {X I J : Type} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (B : Set X) (hb : IsCompact B) (hne : B.Nonempty)
    (V : I → Set X) (W : J → Set X)
    (hv : ∀ i, IsOpen (V i)) (hw : ∀ j, IsOpen (W j))
    (cv : ∀ x ∈ B, ∃ i, x ∈ V i) (cw : ∀ x ∈ B, ∃ j, x ∈ W j)
    (f g : X → ℝ) (a C : I → ℝ) (b D : J → ℝ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 ≤ C i)
    (hd : ∀ j, 0 < b j) (he : ∀ j, 0 ≤ D j)
    (hf : ∀ i, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (μ ({x | x ∈ B ∧ f x ≤ t} ∩ V i)).toReal ≤ C i * t ^ (a i))
    (hg : ∀ j, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (μ ({x | x ∈ B ∧ g x ≤ t} ∩ W j)).toReal ≤ D j * t ^ (b j)) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      (μ {x | x ∈ B ∧ (f x ≤ t ∨ g x ≤ t)}).toReal ≤ K * t ^ ε := by
  obtain ⟨r, L, hr, hL, first⟩ := fwFixedSectionRate μ B hb hne V hv cv f a C ha hc hf
  obtain ⟨s, M, hs, hM, second⟩ := fwFixedSectionRate μ B hb hne W hw cw g b D hd he hg
  refine ⟨min r s, L + M, lt_min hr hs, add_nonneg hL hM, ?_⟩
  intro t ht ht1
  have eq : {x | x ∈ B ∧ (f x ≤ t ∨ g x ≤ t)} =
      {x | x ∈ B ∧ f x ≤ t} ∪ {x | x ∈ B ∧ g x ≤ t} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union, and_or_left]
  rw [eq]
  exact fwTwoTubeMass μ _ _ hL hM ht ht1 (first t ht ht1) (second t ht ht1)

end Q484.Local
