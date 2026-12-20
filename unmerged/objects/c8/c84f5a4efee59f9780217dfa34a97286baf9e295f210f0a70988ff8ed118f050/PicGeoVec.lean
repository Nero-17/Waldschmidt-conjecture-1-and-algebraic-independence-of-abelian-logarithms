import Q484.HeightFull.PicGeoAtlas
import Q484.HeightFull.PicGeoLocal
import Q484.HeightFull.PicGeoFiberEval
import Q484.HeightFull.PicGeoValid
import Q484.HeightFull.PicGeoRegular
import Q484.HeightFull.PicIdealSection
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
attribute [local instance] sectionAlgebra

variable (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)

local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))
/-- A single chart through a complex point provides an origin-preserving
scalar coordinate on the geometric fibre. -/
noncomputable def picGeoPointCoord
    (L : Over C.variety.left) (a : E) (U : C.variety.left.Opens)
    (h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U)
    (A : PicGeoLocal L.hom U.ι) :
    PicGeoPt L.hom a.toMul.left ≃ ℂ := by
  have he : (vectorOpenPoint C U a h).left ≫ U.ι = a.toMul.left :=
    congrArg (fun z => z.left) (vectorOpenPoint_fac C U a h)
  exact (Equiv.cast (congrArg (PicGeoPt L.hom) he.symm)).trans
    ((A.coord (vectorOpenPoint C U a h).left).trans picGeoComplexRing.toEquiv)

noncomputable def picGeoVec
    (L : Over C.variety.left) (a : E)
    (coord : PicGeoPt L.hom a.toMul.left ≃ ℂ)
    (source target : ℂˣ) :
    (ℂ →ₗ[ℂ] ℂ) ≃ PicGeoPt L.hom a.toMul.left where
  toFun g := coord.symm (g source / (target : ℂ))
  invFun z := LinearMap.mul ℂ ℂ (coord z * target / (source : ℂ))
  left_inv g := by
    apply LinearMap.ext
    intro y
    simp only [Equiv.apply_symm_apply]
    change (g source / (target : ℂ) * (target : ℂ) / (source : ℂ)) * y = g y
    have h : ∀ z, g z = z * g 1 := fun z => by
      simpa only [smul_eq_mul,mul_one] using g.map_smul z 1
    rw [h (source : ℂ),h y]
    field_simp <;> ring
  right_inv z := by
    apply coord.injective
    rw [Equiv.apply_symm_apply]
    change (coord z * (target : ℂ) / (source : ℂ)) * (source : ℂ) / (target : ℂ) = coord z
    field_simp <;> ring

theorem picGeoVec_zero
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (a : E) (coord : PicGeoPt L.hom a.toMul.left ≃ ℂ)
    (source target : ℂˣ)
    (hz : (coord.symm 0).val = a.toMul.left ≫ zero) :
    (picGeoVec L a coord source target 0).val = a.toMul.left ≫ zero := by
  change (coord.symm ((0 : ℂ →ₗ[ℂ] ℂ) source / (target : ℂ))).val = _
  rw [LinearMap.zero_apply,zero_div,hz]

#print axioms picGeoVec_zero
end Q484.HeightFull


