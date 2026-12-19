import Q484.Division.ReceivingRows

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.ZeroTower
open Q484.Geometry Q484.Readout Q484.Division

variable {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (expE : (Fin 0 → ℂ) →+ fieldRows E.total ℂ)
    (onto : Function.Surjective expE)

include onto in
theorem ambientSubsingleton {F : Type} [Field F] [Algebra K F] (τ : F →ₐ[K] ℂ) :
    Subsingleton (E.ambientPoints F) := by
  haveI : Subsingleton (E.ambientPoints ℂ) := onto.subsingleton
  exact (receivingPoints_injective E τ).subsingleton

include onto in
theorem pointsSubsingleton : Subsingleton E.points := by
  haveI : Subsingleton (E.ambientPoints ℂ) := onto.subsingleton
  haveI : Epi (fieldPointArrow K ℂ).left := fieldSpecMap_epi K ℂ
  exact (restrictPoints_injective E.total (fieldPointArrow K ℂ)).subsingleton

#print axioms ambientSubsingleton
#print axioms pointsSubsingleton
end Q484.ZeroTower
