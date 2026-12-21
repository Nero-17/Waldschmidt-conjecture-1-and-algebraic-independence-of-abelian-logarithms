import JWGeoFloor
namespace Q484.Refs25
theorem geo_local_dyadic_bound (P p d x : ℝ) (hp : 1 < p)
    (hd : 0 < d) (hx : 0 ≤ x)
    (h : x ≤ (p ^ ⌊P / (3 * (Real.log p / Real.log 2))⌋) ^ d) :
    x ^ d⁻¹ ≤ (2 : ℝ) ^ (P / 3) := by
  have hn := Real.rpow_le_rpow hx h (inv_nonneg.mpr hd.le)
  rw [← Real.rpow_mul (zpow_pos (zero_lt_one.trans hp) _).le,
    mul_inv_cancel₀ hd.ne', Real.rpow_one] at hn
  exact geo_binary_floor_multiplier P p 1 _ hp le_rfl (by simpa using hn)

theorem geo_selected_log_drop {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (P p D a : ℝ) (hP : 0 ≤ P) (hp : 1 < p) (hD : 0 < D)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : D ^ (-a) ≤ ∑ i ∈ s, w i) :
    D ^ (-a) * (P / 3 * Real.log 2 - Real.log p) ≤
      ∑ i ∈ s, w i * ((⌊P / (3 * (Real.log p / Real.log 2))⌋ : ℤ) * Real.log p) := by
  rw [← Finset.sum_mul]
  have hw' := Finset.sum_nonneg hw
  by_cases hA : 0 ≤ P / 3 * Real.log 2 - Real.log p
  · exact (mul_le_mul_of_nonneg_right hs hA).trans
      (mul_le_mul_of_nonneg_left (geo_binary_floor_bounds P p hp).1 hw')
  · have hlog := Real.log_pos hp
    have ht := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hn : 0 ≤ ⌊P / (3 * (Real.log p / Real.log 2))⌋ :=
      Int.floor_nonneg.mpr (by positivity)
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hD _).le
      (le_of_not_ge hA)).trans
        (mul_nonneg hw' (mul_nonneg (Int.cast_nonneg.mpr hn) hlog.le))
#print axioms geo_selected_log_drop
end Q484.Refs25
