import Q484.HeightFull.ActionSubSplit

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry ProductBase
open scoped CategoryTheory.MonObj Classical

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
  [IsGalois L K] [IsAlgClosed K] [CharZero K]

theorem descendImage {B : AbelianVariety L} {Z : Scheme}
    (j : Z ⟶ pullback B.variety.hom (fieldSpecMap L K)) [IsClosedImmersion j] :
    IsClosed (Set.range (j ≫ pullback.fst _ _)) := by
  have : IsIntegralHom (fieldSpecMap L K) := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap L K)))
    rw [IsIntegralHom.SpecMap_iff]
    exact fun z => Algebra.IsIntegral.isIntegral z
  exact (j ≫ pullback.fst _ _).isClosedMap.isClosed_range

#print axioms descendImage
end Q484.HeightFull
