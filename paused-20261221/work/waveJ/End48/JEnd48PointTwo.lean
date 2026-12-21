import Mathlib
namespace Q484.End48
theorem point_two_on_curve {K : Type*} [CommRing K] (θ : K) (hθ : θ ^ 5 - θ ^ 3 - 1 = 0) :
    (5 + 17 * θ + 14 * θ ^ 2 - θ ^ 3 - 4 * θ ^ 4) ^ 2 =
    (-3 - θ + 5 * θ ^ 2 + 4 * θ ^ 3) ^ 3 - (-3 - θ + 5 * θ ^ 2 + 4 * θ ^ 3) := by
  linear_combination (-49 - 196 * θ - 308 * θ ^ 2 - 224 * θ ^ 3 - 64 * θ ^ 4) * hθ
end Q484.End48
