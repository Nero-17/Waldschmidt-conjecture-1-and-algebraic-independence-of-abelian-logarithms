import Mathlib

namespace Q484.HeightFull

theorem rankMilneConjField {L K : Type} [Field L] [NumberField L] [Algebra L ℂ]
    [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K]
    (τ : K →ₐ[L] ℂ) : ∃ σ : K ≃+* K, ∀ x : K, τ (σ x) = star (τ x) := by
  letI : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ L K
  letI : IsAlgClosure ℚ K := ⟨inferInstance, inferInstance⟩
  letI : Algebra K ℂ := τ.toRingHom.toAlgebra
  letI : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun r =>
    (τ.toRingHom.toRatAlgHom.commutes r).symm
  let v := ((starRingEnd ℂ).comp τ.toRingHom).toRatAlgHom
  exact ⟨(v.restrictNormal' K).toRingEquiv, fun x => v.restrictNormal_commutes K x⟩

#print axioms rankMilneConjField
end Q484.HeightFull
