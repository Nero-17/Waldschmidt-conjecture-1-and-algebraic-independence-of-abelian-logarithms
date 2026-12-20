import Q484.HeightComplex.VectorOrbitProject

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {L : Type} [Field L]

theorem markedArchInclInj {F : Type} [Field F] [Algebra L F] [Algebra L ℂ]
    (A : AbelianVariety L) (τ : F →ₐ[L] ℂ) :
    Function.Injective (restrictPoints A.variety (changeArrow τ)) := by
  letI : Algebra F ℂ := τ.toRingHom.toAlgebra
  have : Epi (changeArrow τ).left := fieldSpecMap_epi F ℂ
  exact restrictPoints_injective A.variety (changeArrow τ)

theorem markedArchInfinite {A : AbelianVariety L} {B : Type} [AddCommGroup B]
    (F : Type) [Field F] [Algebra L F] (φ₀ : A.points →+ B)
    (sur : Function.Surjective φ₀) (originPt : B) (hA : addOrderOf originPt = 0) :
    ∃ x : A.pointsOver F, addOrderOf x = 0 := by
  obtain ⟨x,rfl⟩ := sur originPt
  let inc := restrictPoints A.variety (fieldPointArrow L F)
  refine ⟨inc x,?_⟩
  have hk : addOrderOf (inc x) • x = 0 := by
    apply fieldPoints_injective L F A.variety
    rw [map_nsmul,map_zero]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl
  have hd : addOrderOf (φ₀ x) ∣ addOrderOf (inc x) :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [← map_nsmul,hk,map_zero])
  rwa [hA,zero_dvd_iff] at hd

#print axioms markedArchInclInj
#print axioms markedArchInfinite
end Q484.HeightFull
