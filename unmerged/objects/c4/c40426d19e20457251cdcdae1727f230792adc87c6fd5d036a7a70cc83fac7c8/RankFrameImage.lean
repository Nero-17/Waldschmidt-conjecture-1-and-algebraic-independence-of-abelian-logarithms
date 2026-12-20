import Q484.HeightComplex.RankShortEquiv
import Q484.HeightFull.MarkedUnitMapPoint
namespace Q484.Height
open Q484.HeightFull
open scoped Classical
set_option maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency true
local instance ratDec : DecidableEq ℚ := Classical.typeDecidableEq ℚ
variable (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0) (L : Type) [Field L] [CharZero L]

noncomputable def rankFrameImage :
    (W.map (Int.castRingHom ℚ)).Point →+
      (markedShort (algebraMap ℚ L ((W.c₄ : ℚ)/12)) (algebraMap ℚ L ((W.c₆ : ℚ)/216))).Point :=
  (markedMapPoint (algebraMap ℚ L) ((W.c₄ : ℚ)/12) ((W.c₆ : ℚ)/216)).comp
    (rankShortEquiv W hW).toAddMonoidHom

theorem rankFrameImage_injective : Function.Injective (rankFrameImage W hW L) :=
  (markedMapPoint_injective (algebraMap ℚ L) ((W.c₄ : ℚ)/12) ((W.c₆ : ℚ)/216)).comp
    (rankShortEquiv W hW).injective

theorem rankFrameImage_X (A : (W.map (Int.castRingHom ℚ)).Point) (hA : A ≠ 0) :
    markedX (rankFrameImage W hW L A) = algebraMap ℚ L (bernardiX A + (W.b₂ : ℚ)/12) := by
  rw [← rankShortX W hW A hA]
  exact markedMapPoint_X (algebraMap ℚ L) (rankShortEquiv W hW A)

theorem rankFrameImage_Y (A : (W.map (Int.castRingHom ℚ)).Point) (hA : A ≠ 0) :
    markedY (rankFrameImage W hW L A) = algebraMap ℚ L
      (2 * bernardiY A + (W.a₁ : ℚ) * bernardiX A + W.a₃) := by
  rw [← rankShortY W hW A hA]
  exact markedMapPoint_Y (algebraMap ℚ L) (rankShortEquiv W hW A)

#print axioms rankFrameImage_injective
#print axioms rankFrameImage_X
#print axioms rankFrameImage_Y
end Q484.Height
