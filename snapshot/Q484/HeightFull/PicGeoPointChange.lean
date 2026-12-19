import Q484.HeightFull.PicGeoPointPullback
import Q484.HeightFull.PicTotalChange
import Q484.HeightFull.PicGeoPairRatio
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
attribute [local instance] sectionAlgebra

theorem picGeoPointChange (L : Over C.variety.left) (a : E) (U V : C.variety.left.Opens)
    (hu : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U)
    (hv : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V)
    (w : Γ((U ⊓ V : C.variety.left.Opens).toScheme, ⊤)ˣ)
    {i : 𝔸(Unit; U.toScheme) ⟶ L.left} {j : 𝔸(Unit; V.toScheme) ⟶ L.left}
    (H : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι L.hom)
    (G : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι L.hom)
    (glue : picGeoGlueSwap U V w ≫ picGeoGlueFirst V U ≫ j = picGeoGlueFirst U V ≫ i)
    (z : PicGeoPt L.hom a.toMul.left) :
    picGeoPointCoord L a V hv (picGeoLocalPullback G) z =
      ev (vectorOpenPoint C (U ⊓ V) a ⟨hu,hv⟩) w.val *
        picGeoPointCoord L a U hu (picGeoLocalPullback H) z := by
  let x := vectorOpenPoint C (U ⊓ V) a ⟨hu,hv⟩
  have fac (D : C.variety.left.Opens) (h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ D) :
      (vectorOpenPoint C D a h).left ≫ D.ι = a.toMul.left :=
    congrArg (fun y => y.left) (vectorOpenPoint_fac C D a h)
  let c := picGeoPointCoord L a U hu (picGeoLocalPullback H) z
  let t : Spec (.of ℂ) ⟶ (U ⊓ V : C.variety.left.Opens).toScheme := x.left
  have eq := picTotalChange U V w i j glue t (vectorOpenPoint C U a hu).left
    (vectorOpenPoint C V a hv).left ((fac (U ⊓ V) ⟨hu,hv⟩).trans (fac U hu).symm)
    ((fac (U ⊓ V) ⟨hu,hv⟩).trans (fac V hv).symm) (picGeoComplexRing.symm c)
  have he := picGeoPointCoord_eval L a V hv (picGeoLocalPullback G)
    (t.appTop w.val * picGeoComplexRing.symm c) z
    (eq.symm.trans (picGeoPointPullback L a U hu H z))
  rw [map_mul, RingEquiv.apply_symm_apply] at he
  exact he

#print axioms picGeoPointChange
end Q484.HeightFull
