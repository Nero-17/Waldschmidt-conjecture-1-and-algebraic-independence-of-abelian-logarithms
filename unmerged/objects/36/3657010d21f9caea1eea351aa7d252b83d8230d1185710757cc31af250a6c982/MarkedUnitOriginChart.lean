import Q484.HeightFull.VectorProjectiveInfinity
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddGraph Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Main
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) (proj : ℂ →+ C.pointsOver ℂ)

theorem markedUnitOriginChart
    (hx : (0 : C.pointsOver K).toMul.left (⊥ : PrimeSpectrum K) ∉ e ⁻¹ᵁ U K 0)
    (hz : (0 : C.pointsOver K).toMul.left (⊥ : PrimeSpectrum K) ∉ e ⁻¹ᵁ U K 2) :
    ∃ h₀ : (proj 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
      pivotRatios e 1 (proj 0) h₀ = ![0,1,0] := by
  have eq : proj 0 = restrictPoints C.variety (changeArrow (Algebra.ofId K ℂ))
      (0 : C.pointsOver K) := by rw [map_zero,map_zero]
  apply vectorProjectiveOrigin
  · rw [eq]
    exact fun h => hx ((change_mem (Algebra.ofId K ℂ) _ (0 : C.pointsOver K).toMul).mp h)
  · rw [eq]
    exact fun h => hz ((change_mem (Algebra.ofId K ℂ) _ (0 : C.pointsOver K).toMul).mp h)

#print axioms markedUnitOriginChart
end Q484.HeightFull
