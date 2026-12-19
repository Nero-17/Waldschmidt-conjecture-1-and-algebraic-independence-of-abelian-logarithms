import Q484.HeightFull.MarkedUnitMapUnique
import Q484.HeightFull.AbscissaLift
import Q484.HeightFull.VectorGridX
namespace Q484.HeightFull
open Q484.Height
open scoped Classical
set_option maxHeartbeats 1200000

variable {F Ω : Type} [Field F] [Field Ω] {W : WeierstrassCurve.Affine Ω}
    {E : WeierstrassCurve.Affine F}
theorem markedLift_y (f : F →+* Ω) (eq : (E.map f).toAffine = W) (a : E.Point) :
    markedY (abscissaLift f eq a) = f (markedY a) := by
  subst W
  cases a with
  | zero => exact (map_zero f).symm
  | some x y _ =>
    change 2 * f y = f (2*y)
    rw [map_mul,map_ofNat]

theorem markedLift_zero (f : F →+* Ω) (eq : (E.map f).toAffine = W) (a : E.Point) :
    abscissaLift f eq a = 0 ↔ a = 0 := by
  subst W
  exact map_eq_zero_iff _ (abscissaPoint_injective E f)

theorem markedLift_change [CharZero Ω] {L : Type} [Field L] [Algebra L F]
    {g₂ g₃ : L} (l : L →+* Ω) (ml : ((markedShort g₂ g₃).map l).toAffine = W)
    (f : F →+* Ω) (mf : (((markedShort g₂ g₃).baseChange F).map f).toAffine = W)
    (tower : ∀ z, f (algebraMap L F z) = l z)
    (a : (markedShort g₂ g₃).Point) (b : WeierstrassCurve.Affine.Point ((markedShort g₂ g₃).baseChange F))
    (hz : b = 0 ↔ a = 0) (hx : markedX b = algebraMap L F (markedX a))
    (hy : markedY b = algebraMap L F (markedY a)) :
    abscissaLift f mf b = abscissaLift l ml a := by
  refine markedPoint_unique two_ne_zero ?_ ?_ ?_
  · rw [markedLift_zero,markedLift_zero,hz]
  · rw [← abscissaLift_X,← abscissaLift_X,hx,tower]
  · rw [markedLift_y,markedLift_y,hy,tower]

#print axioms markedLift_change
end Q484.HeightFull
