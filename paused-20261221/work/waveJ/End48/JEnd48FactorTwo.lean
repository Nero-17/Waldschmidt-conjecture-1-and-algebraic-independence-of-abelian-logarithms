import Mathlib

namespace Q484.End48

theorem factor_two {R : Type*} [CommRing R] (θ : R) (hθ : θ ^ 5 = θ ^ 3 + 1) :
    ((-3 - θ + 5 * θ ^ 2 + 4 * θ ^ 3) - 1) * θ * (θ - 1) = (-2 - θ + θ ^ 2) ^ 2 ∧
    ((-3 - θ + 5 * θ ^ 2 + 4 * θ ^ 3) + 1) * θ = (-θ - 2 * θ ^ 2 - θ ^ 3 + θ ^ 4) ^ 2 := by
  constructor
  · linear_combination 4 * hθ
  · linear_combination (-θ ^ 3 + 2 * θ ^ 2 + 2 * θ) * hθ

end Q484.End48
