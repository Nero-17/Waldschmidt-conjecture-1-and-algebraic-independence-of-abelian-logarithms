import Mathlib

namespace Q484.HeightDisk
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1400000 in
private theorem fromShortValue (E : WeierstrassCurve K) (x y : K)
    (h : (2*y+E.a₁*x+E.a₃)^2 =
      4*(x+E.b₂/12)^3-E.c₄/12*(x+E.b₂/12)-E.c₆/216) :
    y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆ := by
  simp only [WeierstrassCurve.c₄,WeierstrassCurve.c₆,WeierstrassCurve.b₂,
    WeierstrassCurve.b₄,WeierstrassCurve.b₆] at h
  linear_combination h / 4

set_option maxHeartbeats 1400000 in
theorem valueAffine (E : WeierstrassCurve K) (q F Y t : K) (hq : q ≠ 0)
    (he : Y^2 = 4*F^3 - E.c₄/12*q^4*F - E.c₆/216*q^6)
    (ht : t*Y = -2*q*(F-E.b₂/12*q^2)+E.a₁*t*q*(F-E.b₂/12*q^2)+E.a₃*t*q^3) :
    let x := F/q^2 - E.b₂/12
    let y := (Y/q^3 - E.a₁*x - E.a₃)/2
    (y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆) ∧ t*y = -x := by
  intro x y
  constructor
  · apply fromShortValue
    rw [show 2*y+E.a₁*x+E.a₃ = Y/q^3 by unfold y; ring,
        show x+E.b₂/12 = F/q^2 by unfold x; ring, div_pow, he]
    field_simp
    <;> ring
  · unfold y x
    rw [show t*((Y/q^3-E.a₁*(F/q^2-E.b₂/12)-E.a₃)/2) =
      (t*Y/q^3-t*E.a₁*(F/q^2-E.b₂/12)-t*E.a₃)/2 by ring, ht]
    field_simp
    <;> ring

#print axioms valueAffine
end Q484.HeightDisk
