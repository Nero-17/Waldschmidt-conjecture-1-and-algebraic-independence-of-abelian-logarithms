import Q484.HeightFull.PicGeoPointEval
import Q484.HeightFull.PicGeoLocalPullback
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

theorem picGeoPointPullback (L : Over C.variety.left) (a : E) (U : C.variety.left.Opens)
    (h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U)
    {j : 𝔸(Unit; U.toScheme) ⟶ L.left}
    (H : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) j U.ι L.hom)
    (w : PicGeoPt L.hom a.toMul.left) :
    homOfVector (vectorOpenPoint C U a h).left
      (fun _ : Unit => picGeoComplexRing.symm (picGeoPointCoord L a U h (picGeoLocalPullback H) w)) ≫ j =
      w.val := by
  have he : (vectorOpenPoint C U a h).left ≫ U.ι = a.toMul.left :=
    congrArg (fun z => z.left) (vectorOpenPoint_fac C U a h)
  let A := picGeoLocalPullback H
  let z := picGeoComplexRing.symm (picGeoPointCoord L a U h A w)
  exact (picGeoCoordCastVal (p := L.hom) he.symm
    ((A.coord (vectorOpenPoint C U a h).left).symm z)).symm.trans
      (congrArg Subtype.val ((picGeoPointCoord L a U h A).symm_apply_apply w))

#print axioms picGeoPointPullback
end Q484.HeightFull
