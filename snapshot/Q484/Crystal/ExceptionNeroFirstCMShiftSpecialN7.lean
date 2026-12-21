import Q484.Crystal.ExceptionNeroSpecialN7Canonical
import Q484.Crystal.ExceptionNeroFirstCMShiftCurveN7
namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve
set_option maxHeartbeats 2400000
theorem firstCMShiftSpecialChart {O L : Type} [CommRing O] [Field L] [DecidableEq L]
    [IsAlgClosed L] [Infinite L] [CharP L 3] (red : O →+* L) (ζ : O) (hζ : ζ^3=1)
    (W : WeierstrassCurve L) [W.IsElliptic] (hW : W = ⟨0,0,0,-1,0⟩)
    (i : L) (hi : i^2 = -1) :
    red (ζ^2) = 1 ∧
    (∀ t z : L, red (ζ^2)*(t+z) = t+z) ∧
    (∀ x y (h : W.toAffine.Nonsingular x y), ∃ h',
      (specialN7ZetaEnd W hW).val (.some x y h) = .some (x+1) y h' ∧
      ∀ t z : L, t = x*z → y*z = 1 →
        red (ζ^2)*(t+z) = (x+1)*z ∧ y*z = 1) := by
  have hu := firstCMPositive red ζ hζ 0
  simp only [map_mul,map_add,map_zero,map_one,zero_add,mul_one] at hu
  refine ⟨hu, fun t z => by rw [hu,one_mul], ?_⟩
  intro x y h
  obtain ⟨h',e⟩ := (specialN7EndCoords W hW i hi).1 x y h
  refine ⟨h',e,?_⟩
  intro t z ht hy
  exact ⟨by rw [hu,one_mul,ht,add_mul,one_mul],hy⟩
#print axioms firstCMShiftSpecialChart
end Q484.Crystal.NeroFirstCopy