import Q484.HeightFull.PicGeoIdeal
import Q484.HeightFull.PicGeoCover
import Q484.HeightFull.ActionPolarRingCubic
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
local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))
attribute [local instance] sectionAlgebra

variable (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))

include he image

theorem picGeoIdealCover
    (origin : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
    (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0) (y : C.variety.left) :
    ∃ i : PicGeoIdeal e b, y ∈ i.V := by
  obtain ⟨V,s,f,h,_,v,r⟩ := picGeoCover e a b he image origin regular y
  exact ⟨⟨V,s,f,r,v⟩,h⟩

#print axioms picGeoIdealCover
end Q484.HeightFull

