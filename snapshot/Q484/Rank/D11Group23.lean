import Q484.Rank.D11Subscheme

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry

/-- Restrict the ambient unit, inverse and product to the same reduced
closed subscheme. The sources of the unit and product can be any chosen
models of the terminal object and the fibre square. -/
theorem d11GroupLifts23 {S : Scheme.{0}} {X A T D : Over S}
    (i : X ⟶ A) [IsClosedImmersion i.left]
    [AlgebraicGeometry.IsReduced T.left] [AlgebraicGeometry.IsReduced X.left]
    [AlgebraicGeometry.IsReduced D.left]
    (unit : T ⟶ A) (inv : A ⟶ A) (product : D ⟶ A)
    (hu : Set.range unit.left ⊆ Set.range i.left)
    (hi : Set.range (i ≫ inv).left ⊆ Set.range i.left)
    (hm : Set.range product.left ⊆ Set.range i.left) :
    ∃ (e : T ⟶ X) (v : X ⟶ X) (m : D ⟶ X),
      e ≫ i = unit ∧ v ≫ i = i ≫ inv ∧ m ≫ i = product := by
  obtain ⟨e, he⟩ := d11ClosedLiftRange i unit hu
  obtain ⟨v, hv⟩ := d11ClosedLiftRange i (i ≫ inv) hi
  obtain ⟨m, hmul⟩ := d11ClosedLiftRange i product hm
  exact ⟨e, v, m, he, hv, hmul⟩

#print axioms d11GroupLifts23
end Q484.Rank
