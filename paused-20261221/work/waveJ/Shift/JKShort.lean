import Mathlib

namespace Q484

/-- The long and short equations have the same zero locus under the
coordinate change of §13. The residual is multiplied by four. -/
theorem short_coordinate_residual {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (x y : K) :
    (2*y + W.a₁*x + W.a₃)^2 -
      (4*(x + W.b₂/12)^3 - W.c₄/12*(x + W.b₂/12) - W.c₆/216) =
    4 * (y^2 + W.a₁*x*y + W.a₃*y - (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆)) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

theorem short_coordinate_equation_iff {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (x y : K) :
    (2*y + W.a₁*x + W.a₃)^2 =
      4*(x + W.b₂/12)^3 - W.c₄/12*(x + W.b₂/12) - W.c₆/216 ↔
    y^2 + W.a₁*x*y + W.a₃*y = x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ := by
  rw [← sub_eq_zero, short_coordinate_residual, mul_eq_zero,
    or_iff_right (by norm_num : (4 : K) ≠ 0), sub_eq_zero]

end Q484

#print axioms Q484.short_coordinate_equation_iff
