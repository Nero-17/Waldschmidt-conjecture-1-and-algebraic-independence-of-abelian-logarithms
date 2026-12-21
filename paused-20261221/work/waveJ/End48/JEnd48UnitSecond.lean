import Mathlib

namespace Q484.End48

theorem quintic_second_unit_mod_four {R : Type*} [CommRing R] (θ : R)
    (four : (4 : R) = 0) (quintic : θ ^ 5 = θ ^ 3 + 1) :
    (θ - 1) ^ 31 = 1 + 2 * (θ ^ 2 + θ ^ 3) := by
  have cube : (θ - 1) ^ 3 = θ ^ 3 + θ ^ 2 - θ - 1 := by
    linear_combination (θ - θ ^ 2) * four
  have seventh : (θ - 1) ^ 7 = 1 + θ ^ 3 + 2 * θ ^ 4 := by
    rw [show 7 = 3 * 2 + 1 by decide, pow_succ, pow_mul, cube]
    linear_combination (θ ^ 2 + θ - 2) * quintic + (θ ^ 2 - θ ^ 4 - 1) * four
  have fifteenth : (θ - 1) ^ 15 = θ ^ 2 - θ ^ 3 + θ ^ 4 := by
    rw [show 15 = 7 * 2 + 1 by decide, pow_succ, pow_mul, seventh]
    linear_combination (5 - θ + θ ^ 2 + 4 * θ ^ 4) * quintic + (1 + θ ^ 3) * four
  rw [show 31 = 15 * 2 + 1 by decide, pow_succ, pow_mul, fifteenth]
  linear_combination (9 - 8 * θ + 6 * θ ^ 2 - 3 * θ ^ 3 + θ ^ 4) * quintic +
    (2 - 2 * θ + θ ^ 2 + θ ^ 3 - 2 * θ ^ 4) * four

end Q484.End48
