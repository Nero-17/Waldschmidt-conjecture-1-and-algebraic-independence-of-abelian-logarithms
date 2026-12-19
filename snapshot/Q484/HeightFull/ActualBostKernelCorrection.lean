import Q484.HeightFull.ActualBostKernelOriginPair
import Q484.HeightFull.ActualPolarLawChart

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Q484.Local
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
local notation "V₀" => (actionPolarOpen e b)
local notation "w₀" => ((vectorOpenLE A (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2))

theorem actualBostKernelCorrection
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))
    (o : Spec (.of K) ⟶ (V₀).toScheme)
    (origin : o.appTop (actionPolarParam e b) = 0)
    {D : Scheme.{0}} (p : Spec (.of K) ⟶ D) (f : D ⟶ (V₀).toScheme)
    (hp : p ≫ f = o) (l c z : Γ(D,⊤))
    (line : f.appTop w₀ = l * f.appTop (actionPolarParam e b) + c)
    (corr : ∃ j, z = c * j) : p.appTop z = 0 := by
  obtain ⟨d,hd,_⟩ := actualPolarLawChart e a b he image
  have hw : o.appTop w₀ = 0 := by rw [hd,map_mul,map_pow,origin]; ring
  have h := congrArg p.appTop line
  rw [map_add,map_mul,← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,hp,
    hw,← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,hp,origin,mul_zero,zero_add] at h
  obtain ⟨j,rfl⟩ := corr
  rw [map_mul,← h,zero_mul]

#print axioms actualBostKernelCorrection
end Q484.HeightFull
