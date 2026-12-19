import Q484.HeightFull.PicGeoVec

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
set_option maxHeartbeats 1000000

theorem picGeoCoordZeroPre {S T X D : Scheme} {p : X ⟶ S} {i : T ⟶ S}
    (A : PicGeoLocal p i) (zero : S ⟶ X)
    (hz : ((A.coord (𝟙 T)).symm 0).val = i ≫ zero) (k : D ⟶ T) :
    ((A.coord k).symm 0).val = (k ≫ i) ≫ zero := by
  have h : (A.coord (k ≫ 𝟙 T)).symm 0 =
      picGeoRestrictPre p i (𝟙 T) k ((A.coord (𝟙 T)).symm 0) := by
    apply (A.coord (k ≫ 𝟙 T)).injective
    rw [Equiv.apply_symm_apply, A.natural, Equiv.apply_symm_apply, map_zero]
  calc
    _ = ((A.coord (k ≫ 𝟙 T)).symm 0).val :=
      congrArg (fun f : D ⟶ T => ((A.coord f).symm 0).val) (Category.comp_id k).symm
    _ = k ≫ ((A.coord (𝟙 T)).symm 0).val := congrArg Subtype.val h
    _ = _ := by rw [hz, Category.assoc]

theorem picGeoCoordCastVal {S X D : Scheme} {p : X ⟶ S} {f g : D ⟶ S}
    (h : f = g) (z : PicGeoPt p g) :
    ((Equiv.cast (congrArg (PicGeoPt p) h)).symm z).val = z.val := by
  cases h
  rfl

variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
attribute [local instance] sectionAlgebra

theorem picGeoPointCoord_zero
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (a : E) (U : C.variety.left.Opens)
    (h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U)
    (A : PicGeoLocal L.hom U.ι)
    (hz : ((A.coord (𝟙 U.toScheme)).symm 0).val = U.ι ≫ zero) :
    ((picGeoPointCoord L a U h A).symm 0).val = a.toMul.left ≫ zero := by
  have he : (vectorOpenPoint C U a h).left ≫ U.ι = a.toMul.left :=
    congrArg (fun z => z.left) (vectorOpenPoint_fac C U a h)
  change ((Equiv.cast (congrArg (PicGeoPt L.hom) he.symm)).symm
    ((A.coord (vectorOpenPoint C U a h).left).symm (picGeoComplexRing.symm 0))).val = _
  let k : Spec (.of ℂ) ⟶ U.toScheme := (vectorOpenPoint C U a h).left
  exact (picGeoCoordCastVal (p := L.hom) he.symm
    ((A.coord k).symm (picGeoComplexRing.symm 0))).trans
      ((congrArg (fun z => ((A.coord k).symm z).val) (map_zero picGeoComplexRing.symm)).trans
        ((picGeoCoordZeroPre A zero hz k).trans
          (congrArg (fun f : Spec (.of ℂ) ⟶ C.variety.left => f ≫ zero) he)))

#print axioms picGeoPointCoord_zero
end Q484.HeightFull
