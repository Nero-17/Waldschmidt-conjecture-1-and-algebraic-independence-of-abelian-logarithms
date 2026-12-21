import Mathlib
namespace Q484.U23Round

theorem three_stage_error {E : Type*} [SeminormedAddCommGroup E]
    (Y G initial rounded Z : E) {a b c : ℝ}
    (pre : ‖Y - G - initial‖ ≤ a)
    (param : ‖initial - rounded‖ ≤ b) (drop : ‖rounded - Z‖ ≤ c) :
    ‖Y - G - Z‖ ≤ a + b + c := by
  calc
    ‖Y - G - Z‖ = ‖(Y - G - initial + (initial - rounded)) + (rounded - Z)‖ := by
      congr 1
      abel
    _ ≤ ‖Y - G - initial + (initial - rounded)‖ + ‖rounded - Z‖ := norm_add_le _ _
    _ ≤ a + b + c := add_le_add ((norm_add_le _ _).trans (add_le_add pre param)) drop

theorem three_stage_budget {E : Type*} [SeminormedAddCommGroup E]
    (Y G initial rounded Z : E) {a b c target : ℝ}
    (pre : ‖Y - G - initial‖ ≤ a)
    (param : ‖initial - rounded‖ ≤ b) (drop : ‖rounded - Z‖ ≤ c)
    (ha : 4*a ≤ target) (hb : 4*b ≤ target) (hc : 4*c ≤ target) :
    ‖Y - G - Z‖ ≤ target := by
  apply (three_stage_error Y G initial rounded Z pre param drop).trans
  linarith [norm_nonneg (rounded - Z)]

end Q484.U23Round
