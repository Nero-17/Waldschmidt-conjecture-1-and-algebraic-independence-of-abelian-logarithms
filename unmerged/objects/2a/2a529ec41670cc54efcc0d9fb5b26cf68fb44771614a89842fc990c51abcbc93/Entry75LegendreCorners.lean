import Q484.JointCrystal.Entry75EdgeExpr
namespace Q484.JointCrystal
open Complex
set_option maxHeartbeats 1100000

theorem entry75LogNegUpper (z : ℂ) (h : 0 < z.im) :
    log (-z) = log z - Real.pi * I := by
  have ha : 0 < arg z := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le) ?_
    intro he
    have hz := Complex.arg_eq_zero_iff.mp he.symm
    simp [h.ne', h.ne] at hz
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

theorem entry75EdgeEnds (a b η : ℂ) (H : ℂ → ℂ)
    (h : entry75EdgeExpr a b η H (1/2) = entry75EdgeExpr a b η H (-1/2)) :
    H ((a+b)/2) - H ((b-a)/2) - H ((a-b)/2) + H (-(a+b)/2)
      + log ((a+b)/(a-b)) - log ((a-b)/(a+b)) = η*b := by
  unfold entry75EdgeExpr at h
  dsimp only at h
  push_cast at h
  rw [show -a/2+1/2*b+a = (a+b)/2 by ring,
      show -a/2+1/2*b = (b-a)/2 by ring,
      show -a/2+ -1/2*b+a = (a-b)/2 by ring,
      show -a/2+ -1/2*b = -(a+b)/2 by ring,
      show -((a+b)/2)/((b-a)/2) = (a+b)/(a-b) by
        rw [← neg_sub a b,neg_div 2 (a-b),neg_div_neg_eq,div_div_div_cancel_right₀ (by norm_num : (2:ℂ) ≠ 0)],
      show -((a-b)/2)/(-(a+b)/2) = (a-b)/(a+b) by
        rw [neg_div 2 (a+b),neg_div_neg_eq,div_div_div_cancel_right₀ (by norm_num : (2:ℂ) ≠ 0)]] at h
  linear_combination h

theorem entry75LegendreCorners (a b η θ : ℂ) (H : ℂ → ℂ)
    (orient : 0 < (a/b).im)
    (ha : entry75EdgeExpr a b η H (1/2) = entry75EdgeExpr a b η H (-1/2))
    (hb : entry75EdgeExpr b a θ H (1/2) = entry75EdgeExpr b a θ H (-1/2)) :
    η*b - θ*a = -(2 * Real.pi * I) := by
  have x := entry75EdgeEnds a b η H ha
  have y := entry75EdgeEnds b a θ H hb
  obtain ⟨hu,hl⟩ := entry75CornerRatio a b orient
  have l := entry75LogNegUpper (-((a+b)/(a-b))) (by rw [neg_im]; linarith)
  rw [neg_neg] at l
  have u := entry75LogNegUpper _ hu
  rw [add_comm b a, show (a+b)/(b-a) = -((a+b)/(a-b)) by rw [← neg_sub a b,div_neg],
    show (b-a)/(a+b) = -((a-b)/(a+b)) by rw [← neg_sub a b,neg_div]] at y
  linear_combination y - x + l + u
#print axioms entry75LegendreCorners

end Q484.JointCrystal
