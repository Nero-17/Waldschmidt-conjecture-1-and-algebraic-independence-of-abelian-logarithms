import Mathlib

namespace Q484.Tensor

theorem sepApproxReal (x : ℝ) (q : ℚ) (a c : ℤ)
    (hq : |x - q| < 1 / (q.den : ℝ)^2)
    (ha : 2 * |a| < (q.den : ℤ))
    (he : |(c : ℝ) - a*x| < 1 / (2*(q.den : ℝ))) :
    a = 0 ∧ c = 0 := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have ha' : 2 * |(a : ℝ)| < (q.den : ℝ) := by exact_mod_cast ha
  have hsmall : |(c : ℝ) - a*(q : ℝ)| < 1 / (q.den : ℝ) := by
    rw [show (c : ℝ) - a*(q : ℝ) = (c - a*x) + a*(x-q) by ring]
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_left hq.le (abs_nonneg (a : ℝ))
    have hh : |(a : ℝ)| * (1 / (q.den : ℝ)^2) < 1 / (2*(q.den : ℝ)) := by
      field_simp
      linarith
    exact (add_lt_add he (h.trans_lt hh)).trans_eq (by field_simp; ring)
  have ht : |((c * (q.den : ℤ) - a*q.num : ℤ) : ℝ)| < 1 := by
    rw [Rat.cast_def] at hsmall
    push_cast
    rw [show (c : ℝ)*q.den - a*q.num =
      (c - a*((q.num : ℝ)/q.den))*q.den by field_simp]
    rw [abs_mul,abs_of_pos hd]
    exact (lt_div_iff₀ hd).mp hsmall
  have hi : |c * (q.den : ℤ) - a*q.num| < 1 := by exact_mod_cast ht
  have hzero : c * (q.den : ℤ) = a*q.num := by
    have := abs_lt.mp hi
    omega
  have hdv : (q.den : ℤ) ∣ a := q.isCoprime_num_den.symm.dvd_of_dvd_mul_left
    (by rw [mul_comm, ← hzero]; exact dvd_mul_left _ _)
  have haz : a = 0 := by
    by_contra h
    have := Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr hdv)
    omega
  rw [haz,zero_mul] at hzero
  exact ⟨haz,(mul_eq_zero.mp hzero).resolve_right (by exact_mod_cast q.den_ne_zero)⟩

end Q484.Tensor
