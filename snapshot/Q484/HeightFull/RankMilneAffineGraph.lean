import Q484.HeightFull.RankMilneAffineCore
import Q484.HeightFull.RankMilneAffineOutside
import Q484.HeightFull.RankMilneAffineEval
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option quotPrecheck false
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Crystal Filter
open Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3000000
variable {L K : Type} [Field L] [Field K] [Algebra L K] {A : AbelianVariety L}
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
local notation "pt" => (⊥ : PrimeSpectrum K)
local notation "V" => (e ⁻¹ᵁ U L 2)

theorem rankMilneAffineGraph [Algebra K ℂ]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (a b : L) (image : Set.range e = ↑(vectorCubicSet a b))
    (E : WeierstrassCurve.Affine K) [DecidableEq K]
    (identify : A.pointsOver K ≃+ E.Point)
    (compat : ∀ z x y h, identify z = .some x y h →
        ∃ hy : z.toMul.left pt ∈ V, pivotRatios e 2 z hy = ![x,y,1])
    (f : A.pointsOver K →+ A.pointsOver K) (u : A.variety ⟶ A.variety)
    (hf : ∀ y, (f y).toMul = y.toMul ≫ u) :
    f = 0 ∨ ∃ P Q : Bool → MvPolynomial Bool K, ∀ᶠ x in cofinite,
      onGraph E P Q x (identify (f (identify.symm x))) :=
  rankMilneAffineCore e E identify compat f u hf
    (rankMilneAffineOutside e he a b image E identify compat)
    (rankMilneAffineEval (K:=K) e he)
#print axioms rankMilneAffineGraph
end Q484.HeightFull
