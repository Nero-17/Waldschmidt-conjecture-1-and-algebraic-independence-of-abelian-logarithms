import Q484.HeightFull.ActualOriginCoordinateOpen
import Q484.HeightFull.ActualVectorAtlasCubic
import Q484.HeightFull.VectorOriginCover
import Q484.HeightFull.VectorPlaneCover

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry Q484.Projection.ProjectiveChart Q484.Local Q484.AddSection ActualVectorAtlas
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]

theorem actualOriginCoordinateCover (b : K)
    (cover : (e ⁻¹ᵁ U K 2) ⊔ (e ⁻¹ᵁ U K 1) = ⊤) :
    (e ⁻¹ᵁ U K 2) ⊔ actionPolarOpen e b = ⊤ := by
  let O := e ⁻¹ᵁ U K 1
  have ratio : O.ι ⁻¹ᵁ (e ⁻¹ᵁ U K 2) = O.toScheme.basicOpen (-vectorOpenPivotRatio e 2) := by
    rw [actualOriginRatioEq]
    exact vectorOpenRatio e 1 2
  exact vectorOriginCover _ O 0 (-vectorOpenPivotRatio e 2) (actionPolarDen e b)
    0 (algebraMap K Γ((vectorOpen A O).left,⊤) b)
    (by simp only [actionPolarDen,zero_mul,sub_zero] <;> rfl) ratio cover

theorem actualOriginCoordinateCoverPoints (b : K)
    (zero : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (aff : ∀ y : A.pointsOver ℂ, y ≠ 0 →
      y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2) :
    (e ⁻¹ᵁ U K 2) ⊔ actionPolarOpen e b = ⊤ := by
  apply actualOriginCoordinateCover e b
  apply top_unique
  apply vectorOpenComplexLE A
  intro y _
  by_cases h : y = 0
  · subst y
    exact Or.inr zero
  · exact Or.inl (aff y h)

theorem actualOriginCoordinateAtlas (a b : K)
    (cubic : vectorOpenPivotRatio e 2 = (vectorOpenPivotRatio e 0)^3 +
      algebraMap K _ a * vectorOpenPivotRatio e 0 * (vectorOpenPivotRatio e 2)^2 +
      algebraMap K _ b * (vectorOpenPivotRatio e 2)^3) :
    let U₀ := e ⁻¹ᵁ U K 2
    let V := actionPolarOpen e b
    let r := (vectorOpenLE A (inf_le_right (a := U₀) (b := V))).left
    ∃ (d : Γ((vectorOpen A (U₀ ⊓ V)).left,⊤)) (X : Scheme.{0})
      (π : X ⟶ A.variety.left) (i : 𝔸(Unit; U₀.toScheme) ⟶ X)
      (j : 𝔸(Unit; V.toScheme) ⟶ X),
      d * r.appTop (actionPolarParam e b) = 1 ∧
      IsPullback (𝔸(Unit; U₀.toScheme) ↘ U₀.toScheme) i U₀.ι π ∧
      IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π ∧
      picGeoGlueFirst U₀ V ≫ i = second U₀ V d ≫ j := by
  obtain ⟨ha,basic⟩ := actualOriginCoordinateOpen e a b cubic
  exact fromParameter A (e ⁻¹ᵁ U K 2) (actionPolarOpen e b) ha (actionPolarParam e b) basic

#print axioms actualOriginCoordinateCoverPoints
#print axioms actualOriginCoordinateAtlas
end Q484.HeightFull
