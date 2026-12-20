import Q484.HeightComplex.RankShortEquiv
import Q484.HeightFull.AbscissaShort
namespace Q484.Height
open Q484.HeightFull

theorem rankShortField (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0)
    (L : Type) [Field L] [CharZero L] :
    (markedShort (algebraMap ℚ L ((W.c₄ : ℚ)/12))
      (algebraMap ℚ L ((W.c₆ : ℚ)/216))).IsElliptic := by
  letI := rankShortElliptic W hW
  rw [← markedShort_map]
  constructor
  rw [WeierstrassCurve.map_Δ]
  exact (WeierstrassCurve.IsElliptic.isUnit
    (W := markedShort ((W.c₄ : ℚ)/12) ((W.c₆ : ℚ)/216))).map (algebraMap ℚ L)

#print axioms rankShortField
end Q484.Height
