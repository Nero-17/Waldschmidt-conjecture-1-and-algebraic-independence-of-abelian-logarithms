import Mathlib
namespace Q484.Sampling

/-- The Euler operator on Laurent coefficients in one torus direction.
The weight can be the Laurent Gauss weight at any fixed admissible radius. -/
theorem u11Euler {K I : Type} [NormedField K] [IsUltrametricDist K]
    (exponent : I → ℤ) (a : I → K) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (C : ℝ) (h : ∀ i, ‖a i‖ * w i ≤ C) (J : ℕ) :
    let E : (I → K) → (I → K) := fun b i => (exponent i : K) * b i
    ∀ n < J, ∀ i, E^[n] a i = (exponent i : K)^n * a i ∧
      ‖E^[n] a i‖ * w i ≤ C ∧ (a i = 0 → E^[n] a i = 0) := by
  intro E n _ i
  have formula (r : ℕ) : E^[r] a i = (exponent i : K)^r * a i := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      change (exponent i : K) * E^[r] a i = _
      rw [ih,pow_succ',mul_assoc]
  refine ⟨formula n,?_,fun hi => by rw [formula n,hi,mul_zero]⟩
  rw [formula n,norm_mul,norm_pow,mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (hw i))
    (pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _))).trans (h i)
end Q484.Sampling
