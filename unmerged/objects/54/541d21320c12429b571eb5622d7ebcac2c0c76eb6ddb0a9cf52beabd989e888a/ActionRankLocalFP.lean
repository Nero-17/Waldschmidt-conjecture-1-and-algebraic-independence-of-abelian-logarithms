import Mathlib

open AlgebraicGeometry CategoryTheory

namespace Q484.HeightFull

theorem actionRankLocalFP {R : Type} [CommRing R] [IsNoetherianRing R]
    {X Y : Over (Spec (.of R))} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) : LocallyOfFinitePresentation f.left := by
  haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  haveI : LocallyOfFiniteType (f.left ≫ Y.hom) := by rw [Over.w f]; infer_instance
  exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr
    (locallyOfFiniteType_of_comp f.left Y.hom)

#print axioms actionRankLocalFP
end Q484.HeightFull

