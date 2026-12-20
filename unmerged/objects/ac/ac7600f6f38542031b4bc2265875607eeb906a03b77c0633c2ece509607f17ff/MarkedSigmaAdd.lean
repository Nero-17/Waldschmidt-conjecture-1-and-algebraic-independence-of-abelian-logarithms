import Q484.HeightFull.ChartSlopeDisc
namespace Q484.HeightComplex
open Q484.HeightGrid

theorem markedSigmaAdd {S A X Y ζ : ℂ → ℂ} (d : SlopeDisc S A X Y ζ ⊤)
    {q : ℂ} (hq : S q ≠ 0) (z : ℂ) (hz : S z ≠ 0) :
    (X z - X q) * (S z * S q)^2 = -(S (z + q) * S (z - q)) := by
  rw [d.diff z (by simp) q (by simp), d.coord z (by simp) hz, d.coord q (by simp) hq]
  ring

#print axioms markedSigmaAdd
end Q484.HeightComplex
