import Q484.HeightFull.MarkedCurvePoints
import Q484.Crystal.AffineChart

namespace Q484.HeightFull
variable {F L : Type} [Field F] [Field L]

theorem markedShort_map (σ : F →+* L) (g₂ g₃ : F) :
    ((markedShort g₂ g₃).map σ).toAffine = markedShort (σ g₂) (σ g₃) := by
  have h4 : σ 4 = 4 := by rw [show (4:F) = 1+1+1+1 by norm_num, map_add, map_add, map_add, map_one]; norm_num
  simp [h4, markedShort, WeierstrassCurve.map, WeierstrassCurve.toAffine]

theorem markedX_eq_affineCoords {E : WeierstrassCurve.Affine F} (P : E.Point) :
    markedX P = Q484.Crystal.affineCoords E P false := by
  cases P <;> rfl

end Q484.HeightFull
