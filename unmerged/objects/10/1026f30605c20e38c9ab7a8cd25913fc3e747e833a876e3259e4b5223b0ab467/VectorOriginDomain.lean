import Q484.HeightFull.VectorOpenSquare
open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false

theorem vectorOriginDomain {X : Scheme.{0}} (O : X.Opens) (ho : IsAffineOpen O)
    (h : Γ(O.toScheme,⊤)) :
    let V := O.ι ''ᵁ (O.toScheme.basicOpen h)
    IsAffineOpen V ∧ V ≤ O ∧ O.ι ⁻¹ᵁ V = O.toScheme.basicOpen h := by
  intro V
  haveI : IsAffine O.toScheme := ho
  refine ⟨?_,?_,O.ι.preimage_image_eq _⟩
  · exact ((isAffineOpen_top O.toScheme).basicOpen h).image O.ι
  · rintro _ ⟨x,_,rfl⟩
    exact x.property

#print axioms vectorOriginDomain
end Q484.HeightFull
