import Q484.HeightFull.RankMilneGraph
import Q484.HeightFull.RankMilneAffineGraph

open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Crystal WeierstrassCurve.Affine Filter
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency true

theorem rankMilneClassification {L K I : Type}
    [Field L] [NumberField L] [Algebra L ℂ] [Field K] [Algebra L K] [IsGalois L K]
    [IsAlgClosed K] [CharZero K] {A : AbelianVariety L}
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (τ : K →ₐ[L] ℂ) (g₂ g₃ : L) [(markedShort g₂ g₃).IsElliptic]
    (points : I → (markedShort g₂ g₃).Point)
    (hg₂ : ∃ a : ℚ, g₂ = algebraMap ℚ L a)
    (hg₃ : ∃ a : ℚ, g₃ = algebraMap ℚ L a)
    (hp : ∀ i, ∃ a b : ℚ, markedX (points i) = algebraMap ℚ L a ∧
      markedY (points i) = algebraMap ℚ L b)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (identify : A.pointsOver K ≃+ ((markedShort g₂ g₃).baseChange K).Point)
    (compat : ∀ z x y h, identify z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (uniform : RankMilneRealUniformization) :
    (∀ (d : A.pointsOver K →+ A.pointsOver K) (u : A.variety ⟶ A.variety),
        (∀ y, (d y).toMul = y.toMul ≫ u) → ∃ n : ℤ, ∀ y, d y = n • y) ∨
      ∃ (θ conjugation : Point ((markedShort g₂ g₃).baseChange K) →+ Point ((markedShort g₂ g₃).baseChange K)) (t d : ℤ), t^2 - 4*d ≠ 0 ∧
        (∀ y, θ (θ y) = t • θ y - d • y) ∧
        (∀ i, conjugation (weierstrassBasePoint (markedShort g₂ g₃) K (points i)) = weierstrassBasePoint (markedShort g₂ g₃) K (points i)) ∧
        (∀ y, conjugation (θ y) = t • conjugation y - θ (conjugation y)) ∧
        ∀ (f : A.pointsOver K →+ A.pointsOver K) (u : A.variety ⟶ A.variety),
          (∀ y, (f y).toMul = y.toMul ≫ u) →
          ∃ a c : ℤ, ∀ y, identify (f y) = a • identify y + c • θ (identify y) := by
  letI : Algebra K ℂ := τ.toRingHom.toAlgebra
  exact rankMilneGraph τ g₂ g₃ points hg₂ hg₃ hp identify
    (fun f (u : A.variety ⟶ A.variety) => ∀ y, (f y).toMul = y.toMul ≫ u)
    (rankMilneAffineGraph e he _ _ image _ identify compat) uniform

end Q484.HeightFull
#print axioms Q484.HeightFull.rankMilneClassification
