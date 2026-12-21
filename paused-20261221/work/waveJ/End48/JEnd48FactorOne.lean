import Mathlib
namespace Q484.End48
theorem factor_one {K : Type*} [Field K] [CharZero K] (θ : K) (hθ : θ ^ 5 = θ ^ 3 + 1) :
    (-3 - θ + 5 * θ ^ 2 + 4 * θ ^ 3) = (θ - 1) * (2 + 2 * θ + θ ^ 4) ^ 2 ∧
    (-3 - θ + 5 * θ ^ 2 + 4 * θ ^ 3) ≠ 0 := by
  constructor
  · linear_combination (-(θ ^ 4 - θ ^ 3 + θ ^ 2 + 3 * θ + 1)) * hθ
  · intro hx
    have h : (7 : K) = 0 := by
      linear_combination (44 * θ ^ 2 + 19 * θ - 40) * hθ - (11 * θ ^ 4 - 9 * θ ^ 3 - 7 * θ ^ 2 + 10 * θ - 11) * hx
    norm_num at h
end Q484.End48
