import Q484.HeightFull.ActionRankTorus
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.MonoidalCategory
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
theorem actionRankFlatProducts {R : Type} [CommRing R]
    (X : Over (Spec (.of R))) [Flat X.hom] (J : Type) :
    Flat (𝟙_ (Over (Spec (.of R)))).hom ∧ Flat (X ⊗ X).hom ∧ Flat (schemeTorus R J).hom := by
  refine ⟨?_, ?_, ?_⟩
  · change Flat (𝟙 (Spec (.of R)))
    infer_instance
  · change Flat (pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  · change Flat (Spec.map (CommRingCat.ofHom (algebraMap R (torusRing R J))))
    apply HasRingHomProperty.Spec_iff.mpr
    change (algebraMap R (torusRing R J)).Flat
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
#print axioms actionRankFlatProducts
end Q484.HeightFull
