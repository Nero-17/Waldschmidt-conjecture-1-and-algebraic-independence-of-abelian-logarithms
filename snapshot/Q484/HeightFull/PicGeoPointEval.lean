import Q484.HeightFull.PicGeoPointZero

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
set_option maxHeartbeats 1000000
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
attribute [local instance] sectionAlgebra

theorem picGeoPointCoord_eval
    (L : Over C.variety.left) (a : E) (U : C.variety.left.Opens)
    (h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U)
    (A : PicGeoLocal L.hom U.ι) (z : Γ(Spec (.of ℂ), ⊤))
    (w : PicGeoPt L.hom a.toMul.left)
    (he : ((A.coord (vectorOpenPoint C U a h).left).symm z).val = w.val) :
    picGeoPointCoord L a U h A w = picGeoComplexRing z := by
  have hf : (vectorOpenPoint C U a h).left ≫ U.ι = a.toMul.left :=
    congrArg (fun y => y.left) (vectorOpenPoint_fac C U a h)
  apply (picGeoPointCoord L a U h A).symm.injective
  rw [Equiv.symm_apply_apply]
  symm
  apply Subtype.ext
  change ((Equiv.cast (congrArg (PicGeoPt L.hom) hf.symm)).symm
    ((A.coord (vectorOpenPoint C U a h).left).symm
      (picGeoComplexRing.symm (picGeoComplexRing z)))).val = w.val
  let k : Spec (.of ℂ) ⟶ U.toScheme := (vectorOpenPoint C U a h).left
  exact (picGeoCoordCastVal (p := L.hom) hf.symm
    ((A.coord k).symm (picGeoComplexRing.symm (picGeoComplexRing z)))).trans
      ((congrArg (fun x => ((A.coord k).symm x).val)
        (picGeoComplexRing.symm_apply_apply z)).trans he)

#print axioms picGeoPointCoord_eval
end Q484.HeightFull
