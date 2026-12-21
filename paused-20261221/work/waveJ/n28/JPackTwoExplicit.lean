import JPackN28
namespace Q484.N28
variable {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]

theorem two_explicit_initialized
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hp : ‖(2 : K)‖ < 1) (a e s : K) (hs : s^2 = -(1+a))
    (ha : ‖a‖ = ‖(2 : K)‖^4) :
    InitializedDisk a e 2 0 s 0 := by
  have ht : 0 < ‖(2 : K)‖ := norm_pos_iff.mpr (by norm_num)
  have ha' : ‖a‖ < 1 := by
    rw [ha]
    exact pow_lt_one₀ ht.le hp (by decide)
  have hunit (x : K) (hx : ‖x‖ < 1) : ‖1+x‖ = 1 := by
    apply le_antisymm
    · exact (ultra 1 x).trans (max_le (by simp) hx.le)
    · have h := ultra (1+x) (-x)
      rw [add_neg_cancel_right,norm_one,norm_neg] at h
      exact (le_max_iff.mp h).resolve_right (not_le.mpr hx)
  have hminus : ‖a-1‖ = 1 := by
    rw [norm_sub_rev,sub_eq_add_neg]
    exact hunit (-a) (by simpa using ha')
  have hsn : ‖s‖ = 1 := by
    have hsq : ‖s‖^2 = 1 := by rw [← norm_pow,hs,norm_neg,hunit a ha']
    nlinarith [norm_nonneg s]
  apply initializedDiskAtTwo ultra hp
  · intro i
    have hfirst : ‖2*s/2‖ = 1 := by
      rw [norm_div,norm_mul,hsn,mul_one,div_self ht.ne']
    have hfourth : ‖a/2^4‖ = 1 := by
      rw [norm_div,norm_pow,ha,div_self (pow_ne_zero 4 ht.ne')]
    fin_cases i
    · simpa [longCoeff] using hfirst.le
    · simp [longCoeff,hs]
    · simp [longCoeff]
    · simpa [longCoeff] using hfourth.le
    · simp [longCoeff]
  · have h16 : ‖(16 : K)‖ = ‖(2 : K)‖^4 := by rw [← norm_pow]; norm_num
    unfold longDisc
    rw [norm_div,norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,h16,ha,hminus,
      one_pow,mul_one,← pow_mul,← pow_add]
    exact div_self (pow_ne_zero 12 ht.ne')

end Q484.N28
