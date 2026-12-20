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


theorem sepApproxComplex (q : ℚ) (a b c : ℤ)
    (hq : |4*Real.pi^2 - q| < 1 / (q.den : ℝ)^2)
    (ha : 2 * |a| < (q.den : ℤ))
    (he : ‖(a : ℂ)*(2*Real.pi*Complex.I)^2 + b*(2*Real.pi*Complex.I) + c‖ <
      1 / (2*(q.den : ℝ))) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hr := (Complex.abs_re_le_norm _).trans_lt he
  have hi := (Complex.abs_im_le_norm _).trans_lt he
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,Complex.re_ofNat,Complex.im_ofNat,mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add,sub_zero,zero_sub] at hr hi
  have hreal : |(c : ℝ) - a*(4*Real.pi^2)| < 1 / (2*(q.den : ℝ)) := by
    convert hr using 2
    ring
  obtain ⟨h₁,h₃⟩ := sepApproxReal _ q a c hq ha hreal
  refine ⟨h₁,?_,h₃⟩
  by_contra h
  have hb : (1 : ℝ) ≤ |(b : ℝ)| := by
    have : 1 ≤ |b| := by have := abs_pos.mpr h; omega
    exact_mod_cast this
  have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hh : 1 / (2*(q.den : ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2*q.den)]
    linarith
  simp only [abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hi
  nlinarith [Real.pi_gt_three]


theorem sepApproxLarge {x : ℝ} (hx : Irrational x) (M : ℕ) :
    ∃ q : ℚ, M < q.den ∧ |x - q| < 1 / (q.den : ℝ)^2 := by
  let d := M.factorial
  have hd : 0 < d := Nat.factorial_pos _
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hi : Irrational ((d : ℝ)*x) := irrational_natCast_mul_iff.mpr ⟨hd.ne',hx⟩
  have hp := abs_pos.mpr (sub_ne_zero.mpr (hi.ne_int (round (d*x))))
  obtain ⟨n,hn⟩ := exists_nat_gt ((d : ℝ) / |d*x-round (d*x)|)
  have hn' : 0 < n := by exact_mod_cast (div_pos hd' hp).trans hn
  obtain ⟨q,hq,hqn⟩ := Real.exists_rat_abs_sub_le_and_den_le x hn'
  have hq1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hq2 : (q.den : ℝ) ≤ n := by exact_mod_cast hqn
  refine ⟨q,?_,hq.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by nlinarith))⟩
  by_contra! h
  obtain ⟨k,hk⟩ : q.den ∣ d := Nat.dvd_factorial q.den_pos h
  have hmul : (d : ℝ)*(q : ℝ) = ((k * q.num : ℤ) : ℝ) := by
    rw [hk,Rat.cast_def]
    push_cast
    have : (0 : ℝ) < q.den := by linarith
    field_simp
  have hl := round_le ((d : ℝ)*x) (k*q.num)
  rw [← hmul,← mul_sub,abs_mul,abs_of_pos hd'] at hl
  have hb := hl.trans (mul_le_mul_of_nonneg_left hq hd'.le)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at hb
  rw [div_lt_iff₀ hp] at hn
  have hh : (n : ℝ) ≤ (n+1 : ℝ)*q.den := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hh hp.le]

end Q484.Tensor
