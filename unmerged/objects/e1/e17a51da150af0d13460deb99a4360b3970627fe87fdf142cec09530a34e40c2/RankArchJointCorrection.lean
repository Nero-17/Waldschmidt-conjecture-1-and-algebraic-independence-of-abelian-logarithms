import Q484.HeightComplex.RankFrameLogXY
namespace Q484.HeightFull
open Q484.Height
open scoped Classical
set_option maxHeartbeats 700000

theorem rankArchJointCorrection {I L : Type} [Field L] [Algebra L ℂ]
    {g₂ g₃ : L} {S X Y : ℂ → ℂ}
    (points : I → (markedShort g₂ g₃).Point) (ind : LinearIndependent ℤ points)
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (lg : (markedShort g₂ g₃).Point → ℂ)
    (law : ∀ a, proj (lg a) = markedMapPoint (algebraMap L ℂ) g₂ g₃ a)
    (affine : ∀ z, S z ≠ 0 → ∃ h, proj z = .some (X z) (Y z/2) h)
    (zeros : ∀ z, S z = 0 ↔ proj z = 0)
    (ζ : ℂ → ℂ) (i : I) :
    ζ (lg (points i)) + algebraMap L ℂ (-(1 / (-2 * markedX (points i) / markedY (points i)))) =
      ζ (lg (points i)) - 1 / (-2 * X (lg (points i)) / Y (lg (points i))) := by
  have hz : S (lg (points i)) ≠ 0 := by
    rw [Ne,zeros,law,map_eq_zero_iff _ (markedMapPoint_injective _ _ _)]
    exact ind.ne_zero i
  obtain ⟨hx,hy⟩ := rankFrameLogXY proj affine _ _ hz (law (points i))
  rw [hx,hy,map_neg,map_div₀,map_one,map_div₀,map_mul,map_neg,map_ofNat,sub_eq_add_neg]
#print axioms rankArchJointCorrection
end Q484.HeightFull
