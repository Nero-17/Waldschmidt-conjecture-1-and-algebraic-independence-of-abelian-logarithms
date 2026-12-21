import JPackTwoOne
namespace Q484.N28
variable {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]

theorem two_initialized_large
    (ultra : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hp : ‖(2 : K)‖ < 1) (a e s : K) (hs : s^2 = -(1+a))
    (ha : ‖a‖ = ‖(2 : K)‖⁻¹ ^ 4) : InitializedDisk a e (1/2) 0 s 0 := by
  let u : K := 1 / 2
  have hd : 0 < ‖(2 : K)‖ := norm_pos_iff.mpr (by norm_num)
  have hu : ‖u‖ = ‖(2 : K)‖⁻¹ := by simp [u,norm_div]
  have ha1 : 1 < ‖a‖ := by
    rw [ha]
    have hi : 1 < ‖(2 : K)‖⁻¹ := by
      by_contra! he
      have hle := mul_le_of_le_one_right hd.le he
      rw [mul_inv_cancel₀ hd.ne'] at hle
      exact hp.not_ge hle
    exact one_lt_pow₀ hi (by decide)
  have large (x : K) (hx : ‖x‖ = 1) : ‖a+x‖ = ‖a‖ := by
    apply le_antisymm
    · exact (ultra a x).trans (max_le le_rfl (by rw [hx]; exact ha1.le))
    · have h := ultra (a+x) (-x)
      rw [add_neg_cancel_right,norm_neg,hx] at h
      exact (le_max_iff.mp h).resolve_right (not_le.mpr ha1)
  have hplus : ‖1+a‖ = ‖a‖ := by rw [add_comm]; exact large 1 norm_one
  have hminus : ‖a-1‖ = ‖a‖ := by rw [sub_eq_add_neg]; exact large (-1) (by simp)
  have hsn : ‖s‖ = ‖(2 : K)‖⁻¹ ^ 2 := by
    have heq : ‖s‖^2 = (‖(2 : K)‖⁻¹ ^ 2)^2 := by
      rw [← norm_pow,hs,norm_neg,hplus,ha]
      ring
    nlinarith [norm_nonneg s,sq_nonneg (‖(2 : K)‖⁻¹)]
  apply initializedDiskAtTwo ultra hp a e u 0 s 0
  · have hc1 : ‖2*s/u‖ = 1 := by
      rw [norm_div,norm_mul,hsn,hu]
      field_simp
    have hc4 : ‖a/u^4‖ = 1 := by
      rw [norm_div,norm_pow,ha,hu]
      exact div_self (by positivity)
    intro i
    fin_cases i
    · simpa [longCoeff] using hc1.le
    · simp [longCoeff,hs]
    · simp [longCoeff]
    · simpa [longCoeff] using hc4.le
    · simp [longCoeff]
  · have h16 : ‖(16 : K)‖ = ‖(2 : K)‖^4 := by rw [← norm_pow]; norm_num
    unfold longDisc
    rw [norm_div,norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,h16,hminus,ha,hu]
    field_simp
    <;> ring

end Q484.N28
