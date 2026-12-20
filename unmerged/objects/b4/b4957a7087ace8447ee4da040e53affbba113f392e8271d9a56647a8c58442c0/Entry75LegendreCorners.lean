import Q484.JointCrystal.Entry75EdgeExpr
namespace Q484.JointCrystal
open Complex
set_option maxHeartbeats 1100000

theorem entry75LogNegUpper (z : ℂ) (h : 0 < z.im) :
    log (-z) = log z - Real.pi * I := by
  have ha : 0 < arg z := by
    exact Complex.arg_pos_iff.mpr (Or.inl h)
  have hl := (Complex.log_mul_eq_add_log_sub_two_pi_mul_I_iff
    (x := -1) (y := z)).mpr (by rw [Complex.arg_neg_one]; linarith)
  rw [neg_one_mul,Complex.log_neg_one] at hl
  rw [hl]
  ring

theorem entry75CornerRatio (a b : ℂ) (orient : 0 < (a/b).im) :
    0 < ((a-b)/(a+b)).im ∧ ((a+b)/(a-b)).im < 0 := by
  have h : 0 < a.im*b.re-a.re*b.im := by
    rw [Complex.div_im, ← sub_div] at orient
    exact (div_pos_iff.mp orient).elim And.left
      (fun h => False.elim ((not_lt_of_ge (Complex.normSq_nonneg b)) h.2))
  have h₁ : a+b ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_left he, neg_im, neg_re] at h
    nlinarith
  have h₂ : a-b ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at h
    nlinarith
  rw [Complex.div_im,Complex.div_im,← sub_div,← sub_div]
  constructor
  · refine div_pos ?_ (Complex.normSq_pos.mpr h₁)
    simp only [add_im,add_re,sub_im,sub_re]
    linarith
  · refine div_neg_of_neg_of_pos ?_ (Complex.normSq_pos.mpr h₂)
    simp only [add_im,add_re,sub_im,sub_re]
    linarith

end Q484.JointCrystal
