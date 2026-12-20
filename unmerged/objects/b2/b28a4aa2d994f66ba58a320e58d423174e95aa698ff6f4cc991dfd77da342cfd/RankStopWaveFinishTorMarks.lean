import Q484.HeightComplex.RankFrameImage
namespace Q484.Height
open Q484.HeightFull
open scoped Classical

theorem rankStopWaveFinishTorMarks {I : Type} (W : WeierstrassCurve.Affine ℤ)
    (hW : W.Δ ≠ 0) (L : Type) [Field L] [CharZero L]
    (pts : I → (W.map (Int.castRingHom ℚ)).Point)
    (ind : LinearIndependent ℤ (rankFrameImage W hW L ∘ pts))
    (coords : ∀ i, markedX (rankFrameImage W hW L (pts i)) ≠ 0 ∧
      markedY (rankFrameImage W hW L (pts i)) ≠ 0) :
    (∀ i, pts i ≠ 0) ∧
    (∀ i, ∃ a b : ℚ, markedX (rankFrameImage W hW L (pts i)) = algebraMap ℚ L a ∧
      markedY (rankFrameImage W hW L (pts i)) = algebraMap ℚ L b) ∧
    (∀ i, markedX (rankFrameImage W hW L (pts i)) ≠ 0) ∧
    (∀ i, markedY (rankFrameImage W hW L (pts i)) ≠ 0) := by
  have hn (i : I) : pts i ≠ 0 := by
    intro e
    apply ind.ne_zero i
    rw [Function.comp_apply,e,map_zero]
  exact ⟨hn,fun i => ⟨_,_,rankFrameImage_X W hW L _ (hn i),
    rankFrameImage_Y W hW L _ (hn i)⟩,fun i => (coords i).1,fun i => (coords i).2⟩

#print axioms rankStopWaveFinishTorMarks
end Q484.Height
