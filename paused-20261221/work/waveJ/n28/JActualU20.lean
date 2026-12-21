import U19Actual

namespace Q484.U20Actual

theorem iota_curve_tangent_differential {K : Type*} [Field K]
    (i x y dx dy : K) (hi : i ^ 2 = -1)
    (hc : y ^ 2 = x ^ 3 - 25 * x) (hy : y ≠ 0)
    (ht : 2 * y * dy = (3 * x ^ 2 - 25) * dx) :
    (i * y) ^ 2 = (-x) ^ 3 - 25 * (-x) ∧
    2 * (i * y) * (i * dy) = (3 * (-x) ^ 2 - 25) * (-dx) ∧
    (-dx) / (i * y) = i * (dx / y) := by
  refine ⟨(Q484.U19Actual.iota_on_curve i x y hi hc).1, ?_, ?_⟩
  · rw [show 2 * (i * y) * (i * dy) = i ^ 2 * (2 * y * dy) by ring, hi, ht]
    ring
  · have hi0 : i ≠ 0 := by intro h; simp [h] at hi
    apply (div_eq_iff (mul_ne_zero hi0 hy)).mpr
    calc
      -dx = i ^ 2 * (dx / y * y) := by rw [hi, div_mul_cancel₀ _ hy, neg_one_mul]
      _ = _ := by ring

theorem iota_at_P {K : Type*} [Field K] [CharZero K] (i : K) (hi : i ^ 2 = -1) :
    (i * (75 / 8 : K)) ^ 2 = (-(25 / 4 : K)) ^ 3 - 25 * (-(25 / 4 : K)) ∧
    2 * (i * (75 / 8 : K)) * (i * (1475 / 16 : K)) =
      (3 * (-(25 / 4 : K)) ^ 2 - 25) * (-(75 / 4 : K)) ∧
    (-(75 / 4 : K)) / (i * (75 / 8 : K)) = i * 2 := by
  obtain ⟨hc,ht,hw⟩ := iota_curve_tangent_differential i (25 / 4) (75 / 8)
    (75 / 4) (1475 / 16) hi (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hc,ht,?_⟩
  rw [hw]
  norm_num

end Q484.U20Actual
