import Q484.HeightComplex.RankFrameImage
import Q484.HeightComplex.RankMultipleFree

namespace Q484.Height
open Q484.HeightFull WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 900000

theorem rankStopActualRational {I : Type} [Fintype I]
    (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0)
    (L : Type) [Field L] [CharZero L]
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    (m : ℕ) (hm : 0 < m) :
    let points := fun i => rankFrameImage W hW L (m • P i)
    LinearIndependent ℤ points ∧
      ∀ i, ∃ a b : ℚ, markedX (points i) = algebraMap ℚ L a ∧
        markedY (points i) = algebraMap ℚ L b := by
  intro points
  have ind := rankMultipleFree free m hm
  constructor
  · apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    apply Fintype.linearIndependent_iff.mp ind a _ i
    apply rankFrameImage_injective W hW L
    simp only [map_sum, map_zsmul, map_zero]
    exact ha
  · intro i
    exact ⟨_,_,rankFrameImage_X W hW L _ (ind.ne_zero i),
      rankFrameImage_Y W hW L _ (ind.ne_zero i)⟩

#print axioms rankStopActualRational
end Q484.Height
