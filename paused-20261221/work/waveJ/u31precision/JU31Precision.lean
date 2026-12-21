import Q484.Unnumbered.AppBExec00Price

namespace Q484.Unnumbered

theorem u31_precision_four {E : ℕ} {x : ℝ}
    (h : ∃ a : ℤ, |x - (2:ℝ)^(20*E) * a| ≤ 1/(2:ℝ)^(18*E)) :
    ∃ b : ℤ, |x - (2:ℝ)^(4*E) * b| ≤ 1/(2:ℝ)^(4*E) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨(2:ℤ)^(16*E) * a, ?_⟩
  push_cast
  rw [show 20*E = 4*E + 16*E by omega, pow_add, mul_assoc] at ha
  exact ha.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (show 4*E ≤ 18*E by omega)))

#print axioms u31_precision_four
end Q484.Unnumbered
