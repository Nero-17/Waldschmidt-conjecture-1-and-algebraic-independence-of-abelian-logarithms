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
  · let D := O.toScheme.basicOpen h
    haveI : IsAffine D.toScheme := (isAffineOpen_top O.toScheme).basicOpen h
    have e : Set.range V.ι = Set.range (D.ι ≫ O.ι) := by
      rw [Scheme.Opens.range_ι]
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨⟨y,hy⟩,rfl⟩
      · rintro ⟨y,rfl⟩
        exact ⟨y.val,y.property,rfl⟩
    exact IsAffine.of_isIso (IsOpenImmersion.isoOfRangeEq V.ι (D.ι ≫ O.ι) e).hom
  · rintro _ ⟨x,_,rfl⟩
    exact x.property

#print axioms vectorOriginDomain
end Q484.HeightFull

