import JKSections
namespace Q484.PositiveSection
open scoped TensorProduct
theorem chartEvalUnweighted {F B I : Type} [Field F] [Algebra F ℂ] [CommRing B] [Algebra F B] [Fintype I] (z : I → B) (s : B ⊗[F] ℂ) (x : B →ₐ[F] ℂ) (M : ℕ) (η H : ℝ) (hη : 0 < η) (hframe : 4 * η ≤ ‖frame z x‖) (f : ℂ) (err : ‖chartEval x s * frame z x ^ M - f * frame z x ^ M‖ ≤ H * (2 * η) ^ M) : ‖chartEval x s - f‖ ≤ H * (2 : ℝ) ^ (-(M : ℤ)) := by
  rw [← sub_mul, norm_mul, norm_pow] at err
  have hp : 0 < (4 * η) ^ M := by positivity
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ ‖chartEval x s - f‖ * ‖frame z x‖ ^ M := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hframe M) (norm_nonneg _)
    _ ≤ H * (2 * η) ^ M := err
    _ = _ := by
      rw [zpow_neg, zpow_natCast, mul_assoc, ← inv_pow, ← mul_pow]
      rw [show (2 : ℝ)⁻¹ * (4 * η) = 2 * η by ring]
end Q484.PositiveSection
