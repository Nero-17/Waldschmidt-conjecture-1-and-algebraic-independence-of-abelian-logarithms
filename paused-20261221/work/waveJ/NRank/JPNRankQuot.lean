import Mathlib

namespace Q484.AddChange

/-- The scalar error on the overlap is independent of the frame.
The lower bound on h is used in the normalized frame only. -/
theorem normalized_section_error (s h f u : ℂ) (M : ℕ) (η B : ℝ)
    (hu : u ≠ 0) (hη : 0 < η) (hh : 4 * η ≤ ‖h‖)
    (herr : ‖s - h ^ M * f‖ ≤ B * (2 * η) ^ M) :
    (u * h) ^ M ≠ 0 ∧
    (u ^ M * s) / (u * h) ^ M - f = s / h ^ M - f ∧
    ‖(u ^ M * s) / (u * h) ^ M - f‖ ≤ B / 2 ^ M := by
  have hh0 : 0 < ‖h‖ := lt_of_lt_of_le (by positivity) hh
  have hn : h ≠ 0 := norm_pos_iff.mp hh0
  have he : (u ^ M * s) / (u * h) ^ M - f = s / h ^ M - f := by
    rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero M hu)]
  refine ⟨pow_ne_zero M (mul_ne_zero hu hn), he, ?_⟩
  have quotient : s / h ^ M - f = (s - h ^ M * f) / h ^ M := by
    field_simp
    <;> ring
  rw [he, quotient, norm_div, norm_pow]
  apply (div_le_iff₀ (by positivity : 0 < ‖h‖ ^ M)).mpr
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans herr) (by positivity : 0 < (2 * η) ^ M)
  calc
    _ ≤ B * (2 * η) ^ M := herr
    _ = B / 2 ^ M * (4 * η) ^ M := by
      rw [show 4 * η = 2 * (2 * η) by ring, mul_pow (2 : ℝ) (2 * η)]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh M)
      (by positivity)

end Q484.AddChange
