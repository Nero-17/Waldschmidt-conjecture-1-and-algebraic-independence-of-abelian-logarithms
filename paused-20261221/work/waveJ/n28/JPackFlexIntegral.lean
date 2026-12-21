import N28LongDisk
namespace Q484.N28

theorem flex_integral {K : Type*} [NormedField K] [CharZero K]
    (ultra : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hp : ‖(2 : K)‖ < 1) (x j : K) (hj : ‖j‖ ≤ 1)
    (he : j*(x^3-27) = x^3*(x^3-24)^3) :
    ‖x‖ ≤ 1 ∧ ‖x^3-27‖ = 1 := by
  have hsub (a b : K) : ‖a-b‖ ≤ max ‖a‖ ‖b‖ := by
    simpa [sub_eq_add_neg] using ultra a (-b)
  have dom (a b : K) (h : ‖b‖ < ‖a‖) : ‖a-b‖ = ‖a‖ := by
    apply le_antisymm
    · exact (hsub a b).trans (max_le le_rfl h.le)
    · have ht := ultra (a-b) b
      rw [sub_add_cancel] at ht
      exact (le_max_iff.mp ht).resolve_right (not_le.mpr h)
  have h3 : ‖(3 : K)‖ = 1 := by
    have h := dom 1 (-2) (by simpa using hp)
    rw [show (1 : K) - -2 = 3 by norm_num,norm_one] at h
    exact h
  have h27 : ‖(27 : K)‖ = 1 := by
    rw [show (27 : K) = 3^3 by norm_num,norm_pow,h3,one_pow]
  have h24 : ‖(24 : K)‖ < 1 := by
    rw [show (24 : K) = 2^3*3 by norm_num,norm_mul,norm_pow,h3,mul_one]
    exact pow_lt_one₀ (norm_nonneg _) hp (by decide)
  have hn : ‖j‖ * ‖x^3-27‖ = ‖x^3‖ * ‖x^3-24‖^3 := by
    simpa only [norm_mul,norm_pow] using congrArg norm he
  have hx3 : ‖x^3‖ ≤ 1 := by
    by_contra! hx
    rw [dom (x^3) 27 (by rw [h27]; exact hx),dom (x^3) 24 (h24.trans hx)] at hn
    have hlt : 1 < ‖x^3‖^3 := one_lt_pow₀ hx (by decide)
    have hpos : 0 < ‖x^3‖ := zero_lt_one.trans hx
    have hle := mul_le_mul_of_nonneg_right hj hpos.le
    rw [one_mul,hn] at hle
    exact (not_le_of_gt (lt_mul_of_one_lt_right hpos hlt)) hle
  constructor
  · by_contra! h
    rw [norm_pow] at hx3
    exact (not_le_of_gt (one_lt_pow₀ h (by decide : (3 : ℕ) ≠ 0))) hx3
  · rcases lt_or_eq_of_le hx3 with hlt|heq
    · rw [norm_sub_rev]
      exact (dom 27 (x^3) (by rw [h27]; exact hlt)).trans h27
    · have hd24 := dom (x^3) 24 (by rw [heq]; exact h24)
      have hu := (hsub (x^3) 27).trans (max_le hx3 h27.le)
      rw [hd24,heq,one_pow,one_mul] at hn
      have hl := mul_le_mul_of_nonneg_right hj (norm_nonneg (x^3-27))
      rw [one_mul,hn] at hl
      exact le_antisymm hu hl

end Q484.N28
