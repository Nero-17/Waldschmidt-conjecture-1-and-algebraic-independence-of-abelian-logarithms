import JSGeoSigned
namespace Q484.Refs25
theorem geo_binary_floor_bounds (P p : ℝ) (hp : 1 < p) :
    P / 3 * Real.log 2 - Real.log p ≤
      (⌊P / (3 * (Real.log p / Real.log 2))⌋ : ℤ) * Real.log p ∧
    (⌊P / (3 * (Real.log p / Real.log 2))⌋ : ℤ) * Real.log p ≤ P / 3 * Real.log 2 := by
  have h := Real.log_pos hp
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have he : P / (3 * (Real.log p / Real.log 2)) * Real.log p = P / 3 * Real.log 2 := by
    field_simp [h.ne', h₂.ne'] <;> ring
  constructor
  · have hb := mul_lt_mul_of_pos_right
      (Int.lt_floor_add_one (P / (3 * (Real.log p / Real.log 2)))) h
    rw [he, add_mul, one_mul] at hb
    exact (sub_lt_iff_lt_add.mpr hb).le
  · exact (mul_le_mul_of_nonneg_right
      (Int.floor_le (P / (3 * (Real.log p / Real.log 2)))) h.le).trans_eq he

theorem geo_binary_floor_multiplier (P p r x : ℝ) (hp : 1 < p)
    (hr : r ≤ 1) (hx : x ≤ r * p ^ ⌊P / (3 * (Real.log p / Real.log 2))⌋) :
    x ≤ (2 : ℝ) ^ (P / 3) := by
  have hp0 := zero_lt_one.trans hp
  refine hx.trans ((mul_le_of_le_one_left (zpow_pos hp0 _).le hr).trans ?_)
  apply (Real.log_le_log_iff (zpow_pos hp0 _)
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)).mp
  rw [Real.log_zpow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  exact (geo_binary_floor_bounds P p hp).2
end Q484.Refs25
