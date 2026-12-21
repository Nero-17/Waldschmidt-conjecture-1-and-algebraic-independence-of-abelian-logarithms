import JATowerCorrection
namespace Q484.Local
open scoped Classical
/-- Restrict deleted-point tests to the finite support. At every remaining
place the full regular bound is already available for each coefficient. -/
theorem towerRestrictedTests {G V A E S : Type} [Fintype A]
    (t : G → ℕ) (r : G → Finset V) (deleted : A → Finset E)
    (regular : ∀ g, V → S → A → E → Fin (t g) → Prop)
    (good : ∀ g, V → S → Fin (t g) → Prop)
    (outside : ∀ g v, v ∉ r g → ∀ u i, good g v u i)
    (inside : ∀ g v, v ∈ r g → ∀ u i,
      (∀ z, ∀ x ∈ deleted z, regular g v u z x i) → good g v u i)
    (rows : ∀ g v, v ∈ r g → ∃ bad : Finset (Fin (t g)),
      bad.card ≤ (∑ z, (deleted z).card) ∧
      ∀ i ∉ bad, ∀ u z, ∀ x ∈ deleted z, regular g v u z x i) :
    let df := fun g v z => if v ∈ r g then deleted z else ∅
    (∀ g v, (∑ z, (df g v z).card) ≤ ∑ z, (deleted z).card) ∧
    (∀ g v, v ∉ r g → (∑ z, (df g v z).card) = 0) ∧
    (∀ g v, ∃ bad : Finset (Fin (t g)),
      bad.card ≤ (∑ z, (df g v z).card) ∧
      ∀ i ∉ bad, ∀ u z, ∀ x ∈ df g v z, regular g v u z x i) ∧
    ∀ g v u i, (∀ z, ∀ x ∈ df g v z, regular g v u z x i) → good g v u i := by
  intro df
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g v
    by_cases h : v ∈ r g <;> simp [df, h]
  · intro g v h
    simp [df, h]
  · intro g v
    by_cases h : v ∈ r g
    · simpa only [df, if_pos h] using rows g v h
    · exact ⟨∅, by simp [df, h]⟩
  · intro g v u i h
    by_cases hv : v ∈ r g
    · apply inside g v hv u i
      simpa only [df, if_pos hv] using h
    · exact outside g v hv u i
end Q484.Local
