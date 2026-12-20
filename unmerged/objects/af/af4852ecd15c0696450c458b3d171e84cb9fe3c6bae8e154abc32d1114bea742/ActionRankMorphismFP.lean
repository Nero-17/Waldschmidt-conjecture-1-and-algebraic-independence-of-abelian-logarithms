import Q484.HeightFull.ActionRankLocalFP

open AlgebraicGeometry CategoryTheory

namespace Q484.HeightFull

theorem actionRankMorphismFP {R : Type} [CommRing R] [IsNoetherianRing R]
    {X Y : Over (Spec (.of R))} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [QuasiCompact X.hom] (f : X ⟶ Y) :
    QuasiCompact f.left ∧ LocallyOfFinitePresentation f.left ∧ QuasiSeparated f.left := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
  exact ⟨inferInstance, actionRankLocalFP f, inferInstance⟩

#print axioms actionRankMorphismFP
end Q484.HeightFull
