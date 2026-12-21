import Mathlib

namespace Q484.Unnumbered20

theorem minusLog (n : ℕ) (hn : 0 < n) :
    ∃ b : ℂ, Complex.exp b = (-2 : ℂ)^n ∧ b.im ≠ 0 := by
  refine ⟨(n : ℂ) * ((Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I), ?_, ?_⟩
  · rw [Complex.exp_nat_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, zero_mul, add_zero, zero_add, mul_one]
    exact mul_ne_zero (by exact_mod_cast hn.ne') Real.pi_pos.ne'

#print axioms minusLog

end Q484.Unnumbered20
