import Q484.Tensor.JointAssembly
import Q484.Tensor.GridSelect
import Q484.Tensor.JointBits

namespace Q484.Tensor
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

theorem actualMilneJointPrecision {bits m₀ s₀ t : ℕ} {m prec : ℝ}
    (hm_bits : (bits : ℝ) ≤ m)
    (budget : 2 * m * (((m₀*s₀ : ℕ) : ℝ) + 2) * ((0 : ℝ) + (0 + 1 : ℝ) * t + 1) ≤ 29 * prec) :
    4 * m ≤ 29 * prec ∧ 4 * (bits : ℝ) ≤ 29 * prec := by
  have hm : 0 ≤ m := le_trans (Nat.cast_nonneg bits) hm_bits
  have h₁ : 4 * m ≤ 2 * m * (((m₀*s₀ : ℕ) : ℝ) + 2) := by
    nlinarith only [mul_nonneg hm (Nat.cast_nonneg (α := ℝ) (m₀*s₀))]
  have h₂ : 4 * m ≤ 29 * prec := by
    apply le_trans h₁
    apply le_trans _ budget
    exact le_mul_of_one_le_right (by positivity) (by simp only [zero_add, one_mul]; linarith only [Nat.cast_nonneg (α := ℝ) t])
  exact ⟨h₂, (mul_le_mul_of_nonneg_left hm_bits (by norm_num : (0 : ℝ) ≤ 4)).trans h₂⟩

end Q484.Tensor
