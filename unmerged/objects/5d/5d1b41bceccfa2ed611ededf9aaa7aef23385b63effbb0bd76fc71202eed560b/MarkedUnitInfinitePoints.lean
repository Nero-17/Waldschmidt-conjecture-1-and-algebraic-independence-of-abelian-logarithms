import Q484.HeightFull.MarkedArchInclInj

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange
open scoped CategoryTheory.MonObj

theorem markedUnitInfiniteOfImage {H A : Type} [AddCommGroup H] [AddCommGroup A]
    (φ : H →+ A) (mark : H) (q : A) (hm : φ mark = q) (hq : addOrderOf q = 0) :
    Infinite H := by
  constructor
  intro finite
  letI : Finite H := finite
  have hd : addOrderOf q ∣ addOrderOf mark := by
    rw [← hm, addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul]
    have hk : addOrderOf mark • mark = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl
    rw [hk, map_zero]
  rw [hq, zero_dvd_iff] at hd
  exact (addOrderOf_pos mark).ne' hd

variable {K : Type} [Field K]
theorem markedUnitInfinitePoints (B₀ : Over (Spec (CommRingCat.of K))) [GrpObj B₀]
    [IsCommMonObj B₀] (F : Type) [Field F] [Algebra K F] {A : Type} [AddCommGroup A]
    (φ : schemePoints B₀ (Over.mk (fieldSpecMap K F)) →+ A)
    (mark : schemePoints B₀ (Over.mk (𝟙 (Spec (.of K))))) (q : A)
    (hm : φ (restrictPoints B₀ (fieldPointArrow K F) mark) = q)
    (hq : addOrderOf q = 0) :
    Infinite (schemePoints B₀ (Over.mk (𝟙 (Spec (.of K))))) ∧
      Infinite (schemePoints B₀ (Over.mk (fieldSpecMap K F))) := by
  exact ⟨markedUnitInfiniteOfImage (φ.comp (restrictPoints B₀ (fieldPointArrow K F))) mark q hm hq,
    markedUnitInfiniteOfImage φ (restrictPoints B₀ (fieldPointArrow K F) mark) q hm hq⟩

#print axioms markedUnitInfiniteOfImage
#print axioms markedUnitInfinitePoints
end Q484.HeightFull

