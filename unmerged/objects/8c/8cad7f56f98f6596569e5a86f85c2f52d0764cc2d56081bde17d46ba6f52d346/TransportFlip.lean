import Q484.CrystalFull.TransportRefine

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable (R : Type*) [CommRing R] (B C T : Type u)
  [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
set_option maxHeartbeats 1200000
local notation "Ωm" => KaehlerDifferential.map R R

noncomputable def transportFlip :
    (LinearMap.ker (kahlerTotalNext R B C T) ⧸
      cechBoundaries (kahlerTotalD R B C T) _ (kahlerTotalSquare R B C T)) ≃ₗ[R]
    (LinearMap.ker (kahlerTotalNext R C B T) ⧸
      cechBoundaries (kahlerTotalD R C B T) _ (kahlerTotalSquare R C B T)) := by
  let u := (LinearEquiv.prodComm R B C).toLinearMap
  let v := (LinearEquiv.prodComm R Ω[B⁄R] Ω[C⁄R]).toLinearMap.prodMap
    (-(LinearMap.id : T →ₗ[R] T))
  refine cechH1LocalEquiv (kahlerTotalD R B C T) (kahlerTotalNext R B C T)
    (kahlerTotalD R C B T) (kahlerTotalNext R C B T) (kahlerTotalSquare R B C T)
    (kahlerTotalSquare R C B T) u v (-(LinearMap.id : Ω[T⁄R] →ₗ[R] Ω[T⁄R])) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩
    change ((D R C y,D R B x),-(algebraMap B T x - algebraMap C T y)) =
      ((D R C y,D R B x),algebraMap C T y - algebraMap B T x)
    rw [neg_sub]
  · rintro ⟨⟨x,y⟩,z⟩
    change -(Ωm B T x - Ωm C T y - D R T z) =
      Ωm C T y - Ωm B T x - D R T (-z)
    rw [map_neg]
    abel
  · rintro ⟨⟨x,y⟩,z⟩ hz
    refine ⟨((y,x),-z),0,?_,?_⟩
    · change Ωm C T x - Ωm B T y - D R T z = 0 at hz
      change Ωm B T y - Ωm C T x - D R T (-z) = 0
      rw [map_neg,← sub_eq_zero.mp hz]
      abel
    · rw [map_zero,sub_eq_zero]
      change ((x,y),- -z) = ((x,y),z)
      rw [neg_neg]
  · rintro ⟨⟨x,y⟩,z⟩ ⟨s,t⟩ _ eq
    change ((y,x),-z) =
      ((D R C s,D R B t),algebraMap C T s-algebraMap B T t) at eq
    simp only [Prod.mk.injEq] at eq
    refine ⟨(t,s),?_⟩
    change ((D R B t,D R C s),algebraMap B T t-algebraMap C T s) = ((x,y),z)
    rw [← eq.1.1,← eq.1.2,← neg_sub,← eq.2,neg_neg]

end Q484.Crystal
