import Mathlib
namespace Q484.Sampling
open scoped BigOperators
open NumberField

/-- A common denominator for a varying coefficient family is paid once
at each embedding, also when its power is taken in the coupling. -/
theorem u11Clear {K I : Type} [Field K] [NumberField K]
    (a : I → K) (D : ℕ) (hD : 0 < D) (T : ℕ)
    (integral : ∀ i, IsIntegral ℤ ((D : K) * a i))
    (H : ℝ) (hH : 1 ≤ H)
    (bound : ∀ (σ : K →+* ℂ) i, ‖σ (a i)‖ ≤ H)
    (S : Finset (K →+* ℂ)) (size : S.card ≤ Module.finrank ℚ K) :
    (∀ i, IsIntegral ℤ (((D : K) * a i)^T)) ∧
    ∀ i, ∑ σ ∈ S, Real.log (max 1 ‖σ (((D : K) * a i)^T)‖) ≤
      (Module.finrank ℚ K : ℝ) * (T * (Real.log D + Real.log H)) := by
  refine ⟨fun i => (integral i).pow T, ?_⟩
  intro i
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hdh : (1 : ℝ) ≤ D * H := one_le_mul_of_one_le_of_one_le hd hH
  have hp : 0 < (D : ℝ) := by linarith
  have hh : 0 < H := by linarith
  calc
    _ ≤ ∑ _σ ∈ S, Real.log (((D : ℝ) * H)^T) := by
      apply Finset.sum_le_sum
      intro σ _
      apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      refine max_le (one_le_pow₀ hdh) ?_
      rw [map_pow,map_mul,map_natCast,norm_pow,norm_mul,Complex.norm_natCast]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (bound σ i) hp.le) _
    _ = (S.card : ℝ) * (T * (Real.log D + Real.log H)) := by
      rw [Finset.sum_const,nsmul_eq_mul,Real.log_pow,Real.log_mul hp.ne' hh.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast size)
      (mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg hd) (Real.log_nonneg hH)))
end Q484.Sampling
