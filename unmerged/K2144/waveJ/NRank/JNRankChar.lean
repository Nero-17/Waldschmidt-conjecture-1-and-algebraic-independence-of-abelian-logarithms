import Q484.Charts25.Character

namespace Q484.ChartFull

/-- Coordinate characters suffice to test equality on the period quotient. -/
theorem coordinateCharacters_eq_iff {n : ℕ} {V G : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (z w : Fin n → ℂ) :
    (∀ i, Complex.exp (z i * (2 * Real.pi * Complex.I)) =
      Complex.exp (w i * (2 * Real.pi * Complex.I))) ↔ exp (e z) = exp (e w) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ker]
  have hp : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · intro h i
    obtain ⟨a, ha⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h i)
    refine ⟨a, mul_right_cancel₀ hp ?_⟩
    rw [Pi.sub_apply, sub_mul]
    linear_combination ha
  · intro h i
    obtain ⟨a, ha⟩ := h i
    rw [Pi.sub_apply] at ha
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    exact ⟨a, by rw [← ha]; ring⟩

end Q484.ChartFull
