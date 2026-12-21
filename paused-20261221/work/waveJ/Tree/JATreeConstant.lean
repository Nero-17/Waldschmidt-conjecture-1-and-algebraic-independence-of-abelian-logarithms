import Mathlib

namespace Q484.Curve

theorem tree_constant_of_finite_image {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [PreirreducibleSpace X] [T1Space Y]
    (f : X → Y) (hc : Continuous f) (hf : (Set.range f).Finite) :
    ∀ x y, f x = f y := by
  intro x y
  by_contra h
  have hirr : IsPreirreducible (Set.range f) := by
    rw [← Set.image_univ]
    have hpre : IsPreirreducible (Set.univ : Set X) := by
      obtain ⟨hp⟩ := (inferInstance : PreirreducibleSpace X)
      exact hp
    exact hpre.image f hc.continuousOn
  have hopen : IsOpen (Set.range f \ {f x})ᶜ :=
    (hf.subset Set.diff_subset).isClosed.isOpen_compl
  obtain ⟨z, hz, hz₁, hz₂⟩ := hirr _ _ hopen
    (show IsClosed ({f x} : Set Y) from isClosed_singleton).isOpen_compl
    ⟨f x, ⟨x, rfl⟩, fun hx => hx.2 rfl⟩
    ⟨f y, ⟨y, rfl⟩, Ne.symm h⟩
  exact hz₁ ⟨hz, hz₂⟩

end Q484.Curve
