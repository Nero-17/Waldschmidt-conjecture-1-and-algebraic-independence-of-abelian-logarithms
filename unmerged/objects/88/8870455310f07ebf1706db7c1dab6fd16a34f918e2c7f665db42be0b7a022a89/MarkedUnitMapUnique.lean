import Q484.HeightFull.MarkedUnitMapPoint

namespace Q484.HeightFull
open scoped Classical
variable {F L H : Type} [Field F] [Field L] [AddCommGroup H]

theorem markedPoint_unique {E : WeierstrassCurve.Affine L} (h₂ : (2 : L) ≠ 0)
    {P Q : E.Point} (hz : P = 0 ↔ Q = 0)
    (hx : markedX P = markedX Q) (hy : markedY P = markedY Q) : P = Q := by
  cases P with
  | zero => exact (hz.mp rfl).symm
  | some x y h =>
    cases Q with
    | zero => exact hz.mpr rfl
    | some u v k =>
      change x = u at hx
      change 2*y = 2*v at hy
      have e := mul_left_cancel₀ h₂ hy
      subst u
      subst v
      rfl

theorem markedMapPoint_unique [CharZero L] (σ : F →+* L) {g₂ g₃ : F}
    (φ₀ : H →+ (markedShort g₂ g₃).Point)
    (φ₁ : H →+ (markedShort (σ g₂) (σ g₃)).Point)
    (hz : ∀ a, φ₁ a = 0 ↔ φ₀ a = 0)
    (hx : ∀ a, markedX (φ₁ a) = σ (markedX (φ₀ a)))
    (hy : ∀ a, markedY (φ₁ a) = σ (markedY (φ₀ a))) (a : H) :
    φ₁ a = markedMapPoint σ g₂ g₃ (φ₀ a) := by
  refine markedPoint_unique two_ne_zero ?_
    ((hx a).trans (markedMapPoint_X σ (φ₀ a)).symm)
    ((hy a).trans (markedMapPoint_Y σ (φ₀ a)).symm)
  rw [hz a]
  constructor
  · intro h
    rw [h,map_zero]
  · intro h
    exact markedMapPoint_injective σ g₂ g₃ (h.trans (map_zero _).symm)

#print axioms markedMapPoint_unique
end Q484.HeightFull

