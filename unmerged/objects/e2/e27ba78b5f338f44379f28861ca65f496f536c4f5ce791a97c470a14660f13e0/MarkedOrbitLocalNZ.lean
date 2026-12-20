import Q484.HeightFull.MarkedOrbitLocalLog
import Q484.HeightDisk.GroupRange

namespace Q484.HeightFull
open Q484.HeightDisk PowerSeries
variable (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]) [E.IsElliptic]
    (W T : PowerSeries ℚ_[p])
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (log : E.toAffine.Point →+ ℚ_[p])
    (hl : ∀ z, ‖z‖ ≤ ((p:ℝ)^6)⁻¹ → log (longGroupPoint E W T z) = z)

include h1 h2 h3 h4 h6 hw hflow hl in
theorem markedOrbitLocalNZ (x y : ℚ_[p]) (h : E.toAffine.Nonsingular x y)
    (hx : (p:ℝ)^12 ≤ ‖x‖) : log (.some x y h) ≠ 0 := by
  obtain ⟨z,hz,he⟩ := (groupRange p E W T h1 h2 h3 h4 h6 hw hflow
    (.some x y h)).mpr (.inr ⟨x,y,h,rfl,hx⟩)
  intro hd
  rw [← he,hl z hz] at hd
  rw [hd,longGroupPoint_zero] at he
  cases he

#print axioms markedOrbitLocalNZ
end Q484.HeightFull
