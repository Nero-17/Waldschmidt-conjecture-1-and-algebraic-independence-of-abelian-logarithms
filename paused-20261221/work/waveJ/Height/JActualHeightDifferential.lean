import Q484.Unnumbered20.ShortZero
namespace Q484.Height

theorem actualShortDifferential {K : Type*} [Field K] [CharZero K]
    (d : K →+ K) (x y a₁ a₂ a₃ : K)
    (hc : d (a₁ ^ 2 + 4 * a₂) = 0)
    (hy : y ≠ 0) (hY : 2 * y + a₁ * x + a₃ ≠ 0) :
    let b₂ := a₁ ^ 2 + 4 * a₂
    let X := x + b₂ / 12
    let Y := 2 * y + a₁ * x + a₃
    d X / Y = d x / Y ∧
      -2 * X / Y = -x / y +
        (x * (a₁ * x + a₃) - 2 * y * (b₂ / 12)) / (y * Y) := by
  intro b₂ X Y
  have hc' : d (b₂ / 12) = 0 := by
    have hm : (12 : ℕ) • (b₂ / 12) = b₂ := by
      rw [nsmul_eq_mul]
      norm_num
      <;> ring
    have he := congrArg d hm
    rw [map_nsmul, nsmul_eq_mul] at he
    change d b₂ = 0 at hc
    rw [hc] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  constructor
  · unfold X
    rw [map_add, hc', add_zero]
  · have hn : Y ≠ 0 := hY
    have he : -2 * X / Y - -x / y =
        (x * (a₁ * x + a₃) - 2 * y * (b₂ / 12)) / (y * Y) := by
      apply (eq_div_iff (mul_ne_zero hy hn)).mpr
      rw [sub_mul, mul_comm y Y, ← mul_assoc, div_mul_cancel₀ _ hn,
        mul_comm Y y, ← mul_assoc, div_mul_cancel₀ _ hy]
      unfold X Y
      ring
    rw [← he]
    ring

end Q484.Height