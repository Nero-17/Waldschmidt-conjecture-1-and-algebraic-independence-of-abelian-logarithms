import Mathlib

namespace Q484.CompareFull

open Real

/-- A single precision works for every word up to the prescribed length. -/
theorem moving_uniform_precision (dimension length : ℕ) (B bits : ℝ)
    (hB : 1 ≤ B) :
    ∃ tolerance : ℝ, 0 < tolerance ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ tolerance →
      ∀ j : ℕ, j ≤ length →
      (dimension : ℝ)^j * ((j + 1 : ℕ) : ℝ) * (B + δ)^j * δ ≤
        1 / (2 : ℝ)^bits := by
  let bound := ((dimension : ℝ) + 1)^length * ((length + 1 : ℕ) : ℝ) *
    (B + 1)^length
  have hb : 0 < bound := by
    unfold bound
    positivity
  refine ⟨min 1 ((1 / (2 : ℝ)^bits) / bound), by positivity, ?_⟩
  intro δ hδ hsmall j hj
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hsmall
  have hdim : (dimension : ℝ)^j ≤ ((dimension : ℝ) + 1)^length := by
    exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) j).trans
      (pow_le_pow_right₀ (by simp) hj)
  have hsize : (B + δ)^j ≤ (B + 1)^length := by
    exact (pow_le_pow_left₀ (by linarith) (add_le_add_right h₁ B) j).trans
      (pow_le_pow_right₀ (by linarith) hj)
  have hindex : ((j + 1 : ℕ) : ℝ) ≤ ((length + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hj 1
  have hcoeff : (dimension : ℝ)^j * ((j + 1 : ℕ) : ℝ) * (B + δ)^j ≤ bound := by
    unfold bound
    exact mul_le_mul (mul_le_mul hdim hindex (by positivity) (by positivity))
      hsize (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_right hcoeff hδ).trans
    (by rw [mul_comm bound] ; exact (le_div_iff₀ hb).mp h₂)

end Q484.CompareFull
