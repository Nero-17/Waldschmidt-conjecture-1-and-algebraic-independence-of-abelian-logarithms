import Q484.Corpet25.Model
namespace Q484.Main
theorem JPGeoTranslate {L ι : Type*} [NormedField L] [IsUltrametricDist L]
    (x z : ι → L) (i j : ι) {c : ℝ}
    (hc : 0 < c) (hi : c ≤ ‖x i‖) (hj : ‖z j‖ = 1)
    (hx : ‖x j‖ ≤ 1)
    (hd : ‖x i * z j - x j * z i‖ < c) :
    c ≤ ‖z i‖ ∧ z i ≠ 0 := by
  have h : c ≤ ‖z i‖ := by
    by_contra! hlt
    have hmul : ‖x j * z i‖ < c := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans_lt hlt
    have ht := IsUltrametricDist.dist_triangle_max (x i * z j) (x j * z i) 0
    rw [dist_zero_right, dist_eq_norm, dist_zero_right, norm_mul (x i), hj, mul_one] at ht
    exact (not_lt_of_ge hi) (ht.trans_lt (max_lt hd hmul))
  exact ⟨h, norm_pos_iff.mp (hc.trans_le h)⟩
end Q484.Main
