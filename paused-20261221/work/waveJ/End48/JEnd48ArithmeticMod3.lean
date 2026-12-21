import Mathlib

namespace Q484.End48

theorem arithmetic_mod3_value (x : ZMod 3) :
    x ^ 5 - x ^ 3 - 1 = -1 := by
  have h : ∀ a : ZMod 3, a ^ 5 = a ^ 3 := by decide
  rw [h x, sub_self, zero_sub]

theorem arithmetic_mod3_no_root (x : ZMod 3) :
    x ^ 5 - x ^ 3 - 1 ≠ 0 := by
  rw [arithmetic_mod3_value]
  exact neg_ne_zero.mpr one_ne_zero

theorem arithmetic_integer_no_root (x : ℤ) :
    x ^ 5 - x ^ 3 - 1 ≠ 0 := by
  intro h
  have hc := congrArg (fun a : ℤ => (a : ZMod 3)) h
  exact arithmetic_mod3_no_root (x : ZMod 3) (by simpa using hc)

end Q484.End48
