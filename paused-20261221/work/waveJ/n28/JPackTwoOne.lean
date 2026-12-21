import JPackTwoExplicit
namespace Q484.N28
variable {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]

theorem two_initialized_near_one
    (ultra : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hp : ‖(2 : K)‖ < 1) (a e s : K) (hs : s^2 = 2-a)
    (ha : ‖a-1‖ = ‖(2 : K)‖^4) : InitializedDisk a e 2 1 s 0 := by
  have ht : 0 < ‖(2 : K)‖ := norm_pos_iff.mpr (by norm_num)
  have hsmall : ‖a-1‖ < 1 := by
    rw [ha]
    exact pow_lt_one₀ ht.le hp (by decide)
  have near (x : K) (hx : ‖x-1‖ < 1) : ‖x‖ = 1 := by
    apply le_antisymm
    · have h := ultra (x-1) 1
      rw [sub_add_cancel,norm_one] at h
      exact h.trans (max_le hx.le le_rfl)
    · have h := ultra x (-(x-1))
      rw [show x + -(x-1) = 1 by ring,norm_one,norm_neg] at h
      exact (le_max_iff.mp h).resolve_right (not_le.mpr hx)
  have hu := near a hsmall
  have hsn : ‖s‖ = 1 := by
    have hsq : ‖s‖^2 = 1 := by
      rw [← norm_pow,hs]
      apply near
      rw [show (2 : K)-a-1 = -(a-1) by ring,norm_neg]
      exact hsmall
    nlinarith [norm_nonneg s]
  apply initializedDiskAtTwo ultra hp
  · intro i
    fin_cases i
    · change ‖2*s/2‖ ≤ 1
      rw [norm_div,norm_mul,hsn,mul_one,div_self ht.ne']
    · change ‖(3*(1 : K)-(1+a)-s^2)/2^2‖ ≤ 1
      rw [hs,show 3*(1 : K)-(1+a)-(2-a) = 0 by ring,zero_div,norm_zero]
      exact zero_le_one
    · simp [longCoeff]
    · change ‖(3*(1 : K)^2-2*(1+a)*1+a-2*s*0)/2^4‖ ≤ 1
      rw [show 3*(1 : K)^2-2*(1+a)*1+a-2*s*0 = -(a-1) by ring,
        norm_div,norm_neg,norm_pow,ha,div_self (pow_ne_zero 4 ht.ne')]
    · simp [longCoeff]
  · have h16 : ‖(16 : K)‖ = ‖(2 : K)‖^4 := by rw [← norm_pow]; norm_num
    unfold longDisc
    rw [norm_div,norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,h16,hu,ha,
      one_pow,mul_one,← pow_mul,← pow_add]
    exact div_self (pow_ne_zero 12 ht.ne')
end Q484.N28
