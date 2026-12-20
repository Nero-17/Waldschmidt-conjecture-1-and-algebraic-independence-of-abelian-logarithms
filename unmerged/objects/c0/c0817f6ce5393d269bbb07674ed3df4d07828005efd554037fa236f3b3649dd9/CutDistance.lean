import Q484.Criterion.SectionSpan
import Q484.MovingCompare.Spaces

namespace Q484.OneEquation
open Q484.Readout Q484.Stopping Q484.MovingCompare Q484.Criterion
variable {d k : ℕ}

theorem cutMember (F : Set ((Fin k → Fin d) → ℤ)) (c : (Fin k → Fin d) → ℚ)
    {z : (Fin k → Fin d) → ℂ}
    (hz : z ∈ equationSpace ℂ F ⊓ LinearMap.ker (continuousRationalFunctional ℂ c).toLinearMap) :
    WithLp.toLp 2 z ∈ complexSpace (equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c)) := by
  rw [rational_section_complexify] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

theorem cutWitness (F : Set ((Fin k → Fin d) → ℤ)) (c : (Fin k → Fin d) → ℚ)
    {x z : (Fin k → Fin d) → ℂ}
    (hz : z ∈ equationSpace ℂ F ⊓ LinearMap.ker (continuousRationalFunctional ℂ c).toLinearMap)
    {ε : ℝ} (hx : ‖x-z‖ ≤ ε / ((d:ℝ)^k + 1)) :
    WithLp.toLp 2 z ∈ complexSpace (equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c)) ∧
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin k → Fin d)) - WithLp.toLp 2 z‖ ≤ ε := by
  refine ⟨cutMember F c hz, ?_⟩
  apply le_trans _ ((le_div_iff₀ (by positivity : 0 < (d:ℝ)^k + 1)).mp hx)
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  change ∑ i, ‖(x-z) i‖ ^ 2 ≤ _
  calc
    _ ≤ ∑ _i : Fin k → Fin d, ‖x-z‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (x-z) i) _
    _ = ‖x-z‖ ^ 2 * (d:ℝ)^k := by simp [Fintype.card_fun, mul_comm]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((d:ℝ)^k), pow_nonneg (Nat.cast_nonneg (α := ℝ) d) k]) (sq_nonneg _)

theorem cutDistance (F : Set ((Fin k → Fin d) → ℤ)) (c : (Fin k → Fin d) → ℚ)
    {x z : (Fin k → Fin d) → ℂ}
    (hz : z ∈ equationSpace ℂ F ⊓ LinearMap.ker (continuousRationalFunctional ℂ c).toLinearMap)
    {ε : ℝ} (hx : ‖x-z‖ ≤ ε / ((d:ℝ)^k + 1)) :
    Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin k → Fin d))
      (complexSpace (equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c)) : Set _) ≤ ε := by
  obtain ⟨hm,he⟩ := cutWitness F c hz hx
  exact (Metric.infDist_le_dist_of_mem hm).trans (by rwa [dist_eq_norm])

#print axioms cutWitness
#print axioms cutDistance
end Q484.OneEquation

