import Mathlib
namespace Q484.HeightDisk
variable {K : Type*} [Field K]
set_option maxHeartbeats 1700000

theorem affineChartVelocity (E : WeierstrassCurve K) (x y : K) (hy : y ≠ 0)
    (h : y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆) :
    let t := -x / y
    let w := -1 / y
    w = t^3 + E.a₁*t*w + E.a₂*t^2*w + E.a₃*w^2 + E.a₄*t*w^2 + E.a₆*w^3 ∧
    (x*(3*x^2+2*E.a₂*x+E.a₄-E.a₁*y) - y*(2*y+E.a₁*x+E.a₃)) / y^2 =
      1 - E.a₁*t - E.a₂*t^2 - 2*E.a₃*w - 2*E.a₄*t*w - 3*E.a₆*w^2 := by
  dsimp only
  constructor
  · field_simp
    linear_combination -h
  · field_simp
    linear_combination -3*h

#print axioms affineChartVelocity
end Q484.HeightDisk
