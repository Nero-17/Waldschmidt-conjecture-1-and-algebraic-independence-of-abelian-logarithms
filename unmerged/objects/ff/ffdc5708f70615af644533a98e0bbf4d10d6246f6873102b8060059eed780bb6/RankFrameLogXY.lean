import Q484.HeightComplex.RankFrameLogs
namespace Q484.Height
open Q484.HeightFull Q484.Signed
open scoped Classical
set_option maxHeartbeats 1200000

theorem rankFrameLogXY {K : Type} [Field K] [Algebra K ℂ]
    {g₂ g₃ : K} {S X Y : ℂ → ℂ}
    (proj : ℂ →+ (markedShort (algebraMap K ℂ g₂) (algebraMap K ℂ g₃)).Point)
    (affine : ∀ z, S z ≠ 0 → ∃ h, proj z = .some (X z) (Y z/2) h)
    (a : (markedShort g₂ g₃).Point) (z : ℂ) (hz : S z ≠ 0)
    (e : proj z = markedMapPoint (algebraMap K ℂ) g₂ g₃ a) :
    X z = algebraMap K ℂ (markedX a) ∧ Y z = algebraMap K ℂ (markedY a) := by
  obtain ⟨h,he⟩ := affine z hz
  have hx := markedMapPoint_X (algebraMap K ℂ) a
  have hy := markedMapPoint_Y (algebraMap K ℂ) a
  rw [← e,he] at hx hy
  change 2*(Y z/2) = _ at hy
  exact ⟨hx,by linear_combination hy⟩
#print axioms rankFrameLogXY
end Q484.Height
