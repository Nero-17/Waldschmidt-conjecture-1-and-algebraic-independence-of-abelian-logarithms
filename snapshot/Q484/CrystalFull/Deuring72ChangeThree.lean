import Mathlib

namespace Q484.Crystal
open WeierstrassCurve

variable {K : Type*} [Field K] (W : WeierstrassCurve K) (v : VariableChange K)

theorem deuring72_change_b8 :
    3 * v.r ^ 4 + W.b₂ * v.r ^ 3 + 3 * W.b₄ * v.r ^ 2 + 3 * W.b₆ * v.r + W.b₈ =
      (v.u : K) ^ 8 * (v • W).b₈ := by
  rw [variableChange_b₈, ← mul_assoc, ← mul_pow, v.u.mul_inv, one_pow, one_mul]
  ring

theorem deuring72_change_b6 :
    4 * v.r ^ 3 + W.b₂ * v.r ^ 2 + 2 * W.b₄ * v.r + W.b₆ =
      (v.u : K) ^ 6 * (v • W).b₆ := by
  rw [variableChange_b₆, ← mul_assoc, ← mul_pow, v.u.mul_inv, one_pow, one_mul]
  ring

end Q484.Crystal
