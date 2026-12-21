import Mathlib

open Polynomial

namespace Q484.End48

theorem quintic_mod_two_value (x : ZMod 2) :
    x ^ 5 - x ^ 3 - 1 ≠ 0 := by
  fin_cases x <;> decide

theorem quintic_mod_two_no_root (x : ZMod 2) :
    ¬ (X ^ 5 - X ^ 3 - 1 : (ZMod 2)[X]).IsRoot x := by
  simpa [Polynomial.IsRoot] using quintic_mod_two_value x

theorem quintic_mod_two_no_linear_factor (x : ZMod 2) :
    ¬ (X - C x) ∣ (X ^ 5 - X ^ 3 - 1 : (ZMod 2)[X]) := by
  exact fun h => quintic_mod_two_no_root x (dvd_iff_isRoot.mp h)

end Q484.End48
