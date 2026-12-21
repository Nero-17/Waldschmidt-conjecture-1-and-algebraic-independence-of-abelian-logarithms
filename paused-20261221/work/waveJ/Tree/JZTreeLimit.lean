import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.Basic

open Filter Topology
namespace Q484.Curve

theorem half_period_limit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : V) (hx : x ≠ 0) :
    ∃ u : ℕ → V, u 0 = x ∧ (∀ n, (2 : ℕ) • u (n+1) = u n) ∧
      (∀ n, u n ≠ 0) ∧ Filter.Tendsto u Filter.atTop (nhds 0) := by
  refine ⟨fun n => ((2 : ℝ)⁻¹ ^ n) • x, by simp, ?_, ?_, ?_⟩
  · intro n
    rw [two_nsmul, ← two_smul ℝ, smul_smul, pow_succ',
      ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  · intro n
    exact smul_ne_zero (pow_ne_zero n (inv_ne_zero (by norm_num : (2 : ℝ) ≠ 0))) hx
  · have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
    simpa only [zero_smul] using
      h.smul (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => x) Filter.atTop (nhds x))

end Q484.Curve
