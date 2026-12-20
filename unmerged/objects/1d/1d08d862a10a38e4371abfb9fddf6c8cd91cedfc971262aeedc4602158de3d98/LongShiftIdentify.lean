import Q484.HeightFull.LongShiftAdd
import Q484.HeightDisk.LongPoint
namespace Q484.Height
open Q484.HeightGrid Q484.HeightDisk PowerSeries
set_option maxHeartbeats 1400000

theorem longShiftIdentify {L : Type} [NormedField L] [CharZero L] [DecidableEq L]
    (E : WeierstrassCurve L) (W T : PowerSeries L) (q : L)
    (x y u v X₀ Y₀ U V : L)
    (hx : X₀ = x + E.b₂/12) (hy : Y₀ = 2*y+E.a₁*x+E.a₃)
    (hu : longPointX E W T q = u) (hv : longPointY E W T q = v)
    (pair :
      let F := longX W⁻¹ T E.b₂
      let xq := hValue F q / q^2
      let yq := (-2)*hValue (ySeries F) q / q^3
      X₀ ≠ xq ∧ (X₀-xq)^2*(U+X₀+xq)=(Y₀-yq)^2/4 ∧ (X₀-xq)*(V+Y₀)=(Y₀-yq)*(X₀-U)) :
    let l := E.toAffine.slope x u y v
    let a := E.toAffine.addX x u l
    x ≠ u ∧ U = a + E.b₂/12 ∧ V = 2*E.toAffine.addY x u y l + E.a₁*a + E.a₃ := by
  have ex : hValue (longX W⁻¹ T E.b₂) q / q^2 = u + E.b₂/12 := by
    rw [← hu,longPointX]; ring
  have ey : (-2)*hValue (ySeries (longX W⁻¹ T E.b₂)) q / q^3 = 2*v+E.a₁*u+E.a₃ := by
    rw [← hv,longPointY,hu]; ring
  dsimp only at pair
  rw [hx,hy,ex,ey] at pair
  exact ⟨fun e => pair.1 (by rw [e]),longShiftAdd E x y u v U V pair.1 pair.2⟩
#print axioms longShiftIdentify
end Q484.Height
