import Q484.ChartFull.Approximation

namespace Q484.Charts25

/-- The chart precision fixes a positive integer before the coefficient
field, the frequencies and the polynomial family are selected. -/
theorem chart_common_denominator (bits m d : ℕ) (R : ℝ)
    (hbits : (bits : ℝ) ≤ (m : ℝ) * R ^ (d + 3)) :
    ∃ D : ℕ, 0 < D ∧ Real.log (D : ℝ) ≤ (m : ℝ) * R ^ (d + 3) ∧
      ∀ {F σ Λ : Type} [Field F] (i : F) (q : Λ → MvPolynomial σ F),
        (∀ w e, ∃ a b : ℤ, (2 : F) ^ bits * (q w).coeff e = (a : F) + (b : F) * i) →
        ∀ w e, ∃ a b : ℤ, (D : F) * (q w).coeff e = (a : F) + (b : F) * i := by
  refine ⟨2 ^ bits, by positivity, ?_, ?_⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    exact (mul_le_of_le_one_right (Nat.cast_nonneg bits) hlog).trans hbits
  · intro F σ Λ inst i q h w e
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h w e

end Q484.Charts25
