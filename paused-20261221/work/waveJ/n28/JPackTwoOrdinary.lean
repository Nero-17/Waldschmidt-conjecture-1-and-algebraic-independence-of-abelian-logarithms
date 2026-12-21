import JPackTwoInfinity

namespace Q484.N28
variable {K : Type*} [NormedField K] [CharZero K]

theorem two_j_unit_regions
    (ultra : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hp : ‖(2 : K)‖ < 1) (a j : K) (hj : ‖j‖ = 1)
    (he : j * a^2 * (a-1)^2 = 256 * (1-a+a^2)^3) :
    ‖a‖ = ‖(2 : K)‖^4 ∨ ‖a-1‖ = ‖(2 : K)‖^4 ∨ ‖a‖ = ‖(2 : K)‖⁻¹ ^ 4 := by
  have hd : 0 < ‖(2 : K)‖ := norm_pos_iff.mpr (by norm_num)
  have h256 : ‖(256 : K)‖ = ‖(2 : K)‖^8 := by rw [← norm_pow]; norm_num
  have eq := congrArg norm he
  rw [norm_mul,norm_mul,hj,one_mul,norm_pow,norm_pow,norm_mul,h256,norm_pow,
    show 1-a+a^2 = 1+a*(a-1) by ring] at eq
  have big (x y : K) (h : ‖y‖ < ‖x‖) : ‖x+y‖ = ‖x‖ := by
    apply le_antisymm
    · exact (ultra x y).trans (max_le le_rfl h.le)
    · have hh := ultra (x+y) (-y)
      rw [add_neg_cancel_right,norm_neg] at hh
      exact (le_max_iff.mp hh).resolve_right (not_le.mpr h)
  have small (h : ‖a‖ * ‖a-1‖ < 1) : ‖a‖ * ‖a-1‖ = ‖(2 : K)‖^4 := by
    have h₁ := big 1 (a*(a-1)) (by rw [norm_one,norm_mul]; exact h)
    rw [h₁,norm_one,one_pow,mul_one,← mul_pow,show (8 : ℕ) = 4*2 by decide,pow_mul] at eq
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp eq
  rcases lt_trichotomy ‖a‖ 1 with h|h|h
  · have hb : ‖a-1‖ = 1 := by
      rw [norm_sub_rev,sub_eq_add_neg,big 1 (-a) (by simpa using h),norm_one]
    left
    simpa [hb] using small (by simpa [hb] using h)
  · have hb : ‖a-1‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (ultra _ _).trans (max_le h.le (by simp))
    rcases hb.eq_or_lt with hb'|hb'
    · have hz : ‖1+a*(a-1)‖ ≤ 1 := by
        apply (ultra _ _).trans
        simp [norm_mul,h,hb']
      rw [h,hb',one_pow,one_mul] at eq
      have hlt : ‖(2 : K)‖^8 * ‖1+a*(a-1)‖^3 < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz))
          (pow_lt_one₀ hd.le hp (by decide))
      exact False.elim (hlt.ne eq.symm)
    · right; left
      simpa [h] using small (by simpa [h] using hb')
  · right; right
    have hb : ‖a-1‖ = ‖a‖ := by
      rw [sub_eq_add_neg]
      exact big a (-1) (by simpa using h)
    have hz : ‖1+a*(a-1)‖ = ‖a‖ * ‖a‖ := by
      rw [add_comm,big (a*(a-1)) 1 (by rw [norm_one,norm_mul,hb]; exact (show 1 < ‖a‖ * ‖a‖ by nlinarith)),
        norm_mul,hb]
    rw [hz,hb] at eq
    have ha : 0 < ‖a‖ := zero_lt_one.trans h
    have heq : (‖(2 : K)‖^4 * ‖a‖)^2 = 1 := by
      apply mul_left_cancel₀ (show ‖a‖^4 ≠ 0 by positivity)
      linear_combination -eq
    have hu := (sq_eq_sq₀ (show 0 ≤ ‖(2 : K)‖^4 * ‖a‖ by positivity)
      (show (0:ℝ) ≤ 1 by norm_num)).mp (by simpa using heq)
    rw [inv_pow]
    apply mul_left_cancel₀ (show ‖(2 : K)‖^4 ≠ 0 by positivity)
    rw [hu,mul_inv_cancel₀ (show ‖(2 : K)‖^4 ≠ 0 by positivity)]

theorem ordinary_two_initialized [CompleteSpace K] [IsAlgClosed K]
    (ultra : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hp : ‖(2 : K)‖ < 1) (a j e : K) (hj : ‖j‖ = 1)
    (he : j * a^2 * (a-1)^2 = 256 * (1-a+a^2)^3) :
    ∃ u r s : K, InitializedDisk a e u r s 0 := by
  rcases two_j_unit_regions ultra hp a j hj he with h|h|h
  · obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(1+a)) (by decide : 0 < (2:ℕ))
    exact ⟨2,0,s,two_explicit_initialized ultra hp a e s hs h⟩
  · obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (2-a) (by decide : 0 < (2:ℕ))
    exact ⟨2,1,s,two_initialized_near_one ultra hp a e s hs h⟩
  · obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(1+a)) (by decide : 0 < (2:ℕ))
    exact ⟨1/2,0,s,two_initialized_large ultra hp a e s hs h⟩

end Q484.N28
