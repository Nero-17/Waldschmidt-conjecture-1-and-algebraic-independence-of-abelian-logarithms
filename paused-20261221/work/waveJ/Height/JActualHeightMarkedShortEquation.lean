import JActualHeightDifferential
namespace Q484.Height
theorem actualWeierstrassShort {K : Type*} [Field K] [CharZero K]
    (a₁ a₂ a₃ a₄ a₆ x y : K)
    (h : y ^ 2 + a₁ * x * y + a₃ * y =
      x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) :
    let b₂ := a₁ ^ 2 + 4 * a₂
    let b₄ := 2 * a₄ + a₁ * a₃
    let b₆ := a₃ ^ 2 + 4 * a₆
    let X := x + b₂ / 12
    let Y := 2 * y + a₁ * x + a₃
    let g₂ := b₂ ^ 2 / 12 - 2 * b₄
    let g₃ := -(b₂ ^ 3) / 216 + b₂ * b₄ / 6 - b₆
    Y ^ 2 = 4 * X ^ 3 - g₂ * X - g₃ := by
  dsimp only
  apply sub_eq_zero.mp
  calc
    _ = 4 * ((y ^ 2 + a₁ * x * y + a₃ * y) -
        (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)) := by ring
    _ = 0 := by rw [h, sub_self, mul_zero]
end Q484.Height
