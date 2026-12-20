import Q484.Height.BernardiCoordinates
import Q484.Signed.CMPointFree
import Q484.HeightFull.MarkedUnitPointSlope

namespace Q484.Height
open Q484.Signed Q484.HeightFull WeierstrassCurve.Affine
variable {I : Type} (W : WeierstrassCurve.Affine ℤ)
  (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
  (m : ℕ) (hm : 0 < m) (i : I)
include free hm
theorem rankShortDenom :
    2 * bernardiY (m • P i) + (W.a₁ : ℚ) * bernardiX (m • P i) + W.a₃ ≠ 0 := by
  have hn := cm_point_free free i (2*m) (by omega)
  rw [mul_smul,two_smul] at hn
  cases e : m • P i with
  | zero => exact (cm_point_free free i m hm e).elim
  | some x y h =>
    rw [e] at hn
    intro hz
    apply hn
    apply Point.add_of_Y_eq rfl
    change 2*y + (W.a₁ : ℚ)*x + W.a₃ = 0 at hz
    simp only [negY,WeierstrassCurve.map,Int.coe_castRingHom]
    linear_combination hz

#print axioms rankShortDenom
end Q484.Height
