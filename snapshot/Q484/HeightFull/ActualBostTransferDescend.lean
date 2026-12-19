import Q484.HeightFull.ActualBostTransfer
import Q484.HeightFull.ActualBostTransferArrow
import Q484.HeightFull.ActualArrowDescend

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Main
open Q484.Projection.ProjectiveChart Q484.Local Q484.HeightGrid Q484.Height
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] (L : Type) [Field L] [Algebra K L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem actualBostTransferDescend [CharZero K] {A : AbelianVariety K}
    (E : VectorExtension A)
    (h : ∀ F : VectorExtension A, ∃! _u : ActualArrowOver E F L, True) :
    E.universal :=
  actualBostTransferArrow E (fun F => actualArrowDescend E F L (h F))

theorem actualBostTransferDescendCurve [NumberField K] (g₂ g₃ : K)
    [(markedShort g₂ g₃).IsElliptic]
    (short : ∀ [GrpObj (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)]
      [IsCommMonObj (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)]
      [Smooth (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆).hom]
      [GeometricallyConnected (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆).hom],
      let A := vectorCubicAbelianClassical (markedShort g₂ g₃).a₄
        (markedShort g₂ g₃).a₆ (vectorCubicConnected _ _)
      ∃ E : VectorExtension A, E.degree = 1 ∧
        ∀ F : VectorExtension A, ∃! _u : ActualArrowOver E F L, True) :
    PicBostCurve g₂ g₃ := by
  apply actualBostTransferCurve
  intro g c s h
  obtain ⟨E,hd,geom⟩ := @short g c s h
  exact ⟨E,actualBostTransferDescend L E geom,hd⟩

#print axioms actualBostTransferDescend
#print axioms actualBostTransferDescendCurve
end Q484.HeightFull
