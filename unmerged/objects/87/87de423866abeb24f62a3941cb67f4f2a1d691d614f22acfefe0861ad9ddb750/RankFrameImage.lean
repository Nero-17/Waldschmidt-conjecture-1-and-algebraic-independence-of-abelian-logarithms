import Q484.HeightComplex.RankShortEquiv
import Q484.HeightFull.MarkedUnitMapPoint
namespace Q484.Height
open Q484.HeightFull
open scoped Classical
set_option maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency true
variable (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0) (L : Type) [Field L] [CharZero L]

noncomputable def rankFrameMap {K : Type} [Field K] [d : DecidableEq K] (σ : K →+* L) (g₂ g₃ : K) :
    (markedShort g₂ g₃).Point →+ (markedShort (σ g₂) (σ g₃)).Point := by
  have hd : d = Classical.typeDecidableEq K := Subsingleton.elim _ _
  subst d
  exact markedMapPoint σ g₂ g₃

theorem rankFrameMap_eq {K : Type} [Field K] [d : DecidableEq K] (σ : K →+* L) (g₂ g₃ : K)
    (A : (markedShort g₂ g₃).Point) : rankFrameMap L σ g₂ g₃ A = markedMapPoint σ g₂ g₃ A := by
  have hd : d = Classical.typeDecidableEq K := Subsingleton.elim _ _
  subst d
  rfl

noncomputable def rankFrameImage :
    (W.map (Int.castRingHom ℚ)).Point →+
      (markedShort (algebraMap ℚ L ((W.c₄ : ℚ)/12)) (algebraMap ℚ L ((W.c₆ : ℚ)/216))).Point :=
  (rankFrameMap L (algebraMap ℚ L) ((W.c₄ : ℚ)/12) ((W.c₆ : ℚ)/216)).comp
    (rankShortEquiv W hW).toAddMonoidHom

theorem rankFrameImage_injective : Function.Injective (rankFrameImage W hW L) :=
  by
    intro x y e
    simp only [rankFrameImage,AddMonoidHom.comp_apply,rankFrameMap_eq] at e
    exact (rankShortEquiv W hW).injective (markedMapPoint_injective _ _ _ e)

theorem rankFrameImage_X (A : (W.map (Int.castRingHom ℚ)).Point) (hA : A ≠ 0) :
    markedX (rankFrameImage W hW L A) = algebraMap ℚ L (bernardiX A + (W.b₂ : ℚ)/12) := by
  rw [rankFrameImage,AddMonoidHom.comp_apply,rankFrameMap_eq,← rankShortX W hW A hA]
  exact markedMapPoint_X (algebraMap ℚ L) (rankShortEquiv W hW A)

theorem rankFrameImage_Y (A : (W.map (Int.castRingHom ℚ)).Point) (hA : A ≠ 0) :
    markedY (rankFrameImage W hW L A) = algebraMap ℚ L
      (2 * bernardiY A + (W.a₁ : ℚ) * bernardiX A + W.a₃) := by
  rw [rankFrameImage,AddMonoidHom.comp_apply,rankFrameMap_eq,← rankShortY W hW A hA]
  exact markedMapPoint_Y (algebraMap ℚ L) (rankShortEquiv W hW A)

#print axioms rankFrameImage_injective
#print axioms rankFrameImage_X
#print axioms rankFrameImage_Y
end Q484.Height
