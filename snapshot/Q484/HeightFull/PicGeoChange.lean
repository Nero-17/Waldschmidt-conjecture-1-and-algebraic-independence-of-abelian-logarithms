import Q484.HeightFull.PicGeoVec
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))

theorem picGeoVec_change (L : Over C.variety.left) (a : E)
    (A B : PicGeoPt L.hom a.toMul.left ≃ ℂ)
    (s t l r : ℂˣ) (changeCoord : ∀ z, B z * (r : ℂ) = A z * (l : ℂ))
    (g : ℂ →ₗ[ℂ] ℂ) :
    g ((s : ℂ) * (l : ℂ)) =
      B (picGeoVec L a A s t g) * ((t : ℂ) * (r : ℂ)) := by
  have h : A (picGeoVec L a A s t g) * (t : ℂ) = g s := by
    change A (A.symm (g s / (t : ℂ))) * (t : ℂ) = g s
    rw [Equiv.apply_symm_apply, div_mul_cancel₀ _ t.ne_zero]
  rw [mul_comm (s : ℂ), ← smul_eq_mul, map_smul, smul_eq_mul,
    mul_comm (t : ℂ), ← mul_assoc, changeCoord, mul_comm (A _), mul_assoc, h]

theorem picGeoChange (L : Over C.variety.left) (a : E)
    (U V : C.variety.left.Opens)
    (hu : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U)
    (hv : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V)
    (A : PicGeoLocal L.hom U.ι) (B : PicGeoLocal L.hom V.ι)
    (s t l r : ℂˣ) (s' t' : ℂ)
    (hs : s' = (s : ℂ) * (l : ℂ)) (ht : t' = (t : ℂ) * (r : ℂ))
    (changeCoord : ∀ z, picGeoPointCoord L a V hv B z * (r : ℂ) =
      picGeoPointCoord L a U hu A z * (l : ℂ))
    (g : ℂ →ₗ[ℂ] ℂ) :
    g s' = picGeoPointCoord L a V hv B
      (picGeoVec L a (picGeoPointCoord L a U hu A) s t g) * t' := by
  rw [hs, ht]
  exact picGeoVec_change L a _ _ s t l r changeCoord g

#print axioms picGeoChange
end Q484.HeightFull
