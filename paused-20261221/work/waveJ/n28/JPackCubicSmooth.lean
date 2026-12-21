import JActualU20

namespace Q484.U20Actual
variable {K : Type*} [Field K] [CharZero K]

theorem cubic_gradient_nonzero (X Y Z : K) (hn : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) :
    25 * Z ^ 2 - 3 * X ^ 2 ≠ 0 ∨ 2 * Y * Z ≠ 0 ∨ Y ^ 2 + 50 * X * Z ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨hx,hy,hz⟩ := h
  by_cases hZ : Z = 0
  · have hX : X = 0 := by
      by_contra hX
      have he : 3 * X ^ 2 = 0 := by simpa [hZ] using hx
      exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX)) he
    have hY : Y = 0 := by
      by_contra hY
      have he : Y ^ 2 = 0 := by simpa [hZ] using hz
      exact (pow_ne_zero 2 hY) he
    simp [hX,hY,hZ] at hn
  · have hY : Y = 0 := by
      by_contra hY
      exact (mul_ne_zero (mul_ne_zero (by norm_num) hY) hZ) hy
    have hX : X = 0 := by
      by_contra hX
      have he : 50 * X * Z = 0 := by simpa [hY] using hz
      exact (mul_ne_zero (mul_ne_zero (by norm_num) hX) hZ) he
    have he : 25 * Z ^ 2 = 0 := by simpa [hX] using hx
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hZ)) he

theorem iota_projective_smooth (i X Y Z : K) (hi : i ^ 2 = -1)
    (hn : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) (hc : Y ^ 2 * Z = X ^ 3 - 25 * X * Z ^ 2) :
    (i * Y) ^ 2 * Z = (-X) ^ 3 - 25 * (-X) * Z ^ 2 ∧
    (25 * Z ^ 2 - 3 * (-X) ^ 2 ≠ 0 ∨ 2 * (i * Y) * Z ≠ 0 ∨
     (i * Y) ^ 2 + 50 * (-X) * Z ≠ 0) := by
  have hi0 : i ≠ 0 := by intro h; simp [h] at hi
  constructor
  · rw [mul_pow, hi, mul_assoc, hc]
    ring
  · apply cubic_gradient_nonzero
    rcases hn with hX | hY | hZ
    · exact Or.inl (neg_ne_zero.mpr hX)
    · exact Or.inr (Or.inl (mul_ne_zero hi0 hY))
    · exact Or.inr (Or.inr hZ)

end Q484.U20Actual
