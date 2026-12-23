import JMapBridgeN6CompactSmoothingOperator
import Mathlib.Analysis.Normed.Operator.Extend

namespace Q484.PackSeven
open Filter Topology
set_option maxHeartbeats 2000000

/- N6Kodaira: at the scalar smoothing step of n6CompactSmoothingOperator
   use B for Bsm and max C 0 for CU. The first three conclusions supply
   actU, boundU and coreU. Replace ιU,denseU with the smooth-core inclusion
   and its density, and Q,fin,bound,approx with the actual finite-rank
   regularizers and their estimates. The component and commutator data
   must still be verified for the same Q when rechecking the call. -/
theorem n6FiniteSmoothingScalar {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (ιU : E →ₗᵢ[ℝ] U) (denseU : DenseRange ιU)
    (Q : ℕ → E →ₗ[ℝ] E) (fin : ∀ k, FiniteDimensional ℝ (LinearMap.range (Q k)))
    (C : ℝ) (bound : ∀ k u, ‖Q k u‖ ≤ C * ‖u‖)
    (approx : ∀ u, Tendsto (fun k => Q k u) atTop (𝓝 u)) :
    ∃ B : ℕ → U →L[ℝ] U,
      (∀ k x, B k (ιU x) = ιU (Q k x)) ∧
      (∀ k, ‖B k‖ ≤ max C 0) ∧
      (∀ u, Tendsto (fun k => B k (ιU u)) atTop (𝓝 (ιU u))) ∧
      ∀ k, FiniteDimensional ℝ ((LinearMap.range (Q k)).map ιU.toLinearMap) ∧
        LinearMap.range (B k).toLinearMap ≤ (LinearMap.range (Q k)).map ιU.toLinearMap := by
  let F := fun k => ιU.toLinearMap.comp (Q k)
  let B := fun k => (F k).extendOfNorm ιU.toLinearMap
  have hd : DenseRange ιU.toLinearMap := denseU
  have est (k : ℕ) (x : E) : ‖F k x‖ ≤ max C 0 * ‖ιU.toLinearMap x‖ := by
    change ‖ιU (Q k x)‖ ≤ max C 0 * ‖ιU x‖
    rw [ιU.norm_map, ιU.norm_map]
    exact (bound k x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have act (k : ℕ) (x : E) : B k (ιU x) = ιU (Q k x) :=
    LinearMap.extendOfNorm_eq (f := F k) hd ⟨max C 0, est k⟩ x
  refine ⟨B, act, fun k => LinearMap.opNorm_extendOfNorm_le (f := F k) hd
    (le_max_right C 0) (est k), ?_, ?_⟩
  · intro u
    simp only [act]
    exact (ιU.continuous.tendsto u).comp (approx u)
  · intro k
    letI : FiniteDimensional ℝ (LinearMap.range (Q k)) := fin k
    let L := (LinearMap.range (Q k)).map ιU.toLinearMap
    have hc : IsClosed (L : Set U) := L.closed_of_finiteDimensional
    have sub : Set.range ιU ⊆ (B k) ⁻¹' (L : Set U) := by
      rintro _ ⟨x,rfl⟩
      change B k (ιU x) ∈ L
      rw [act]
      exact ⟨Q k x, LinearMap.mem_range_self _ x, rfl⟩
    refine ⟨inferInstance, ?_⟩
    rintro _ ⟨y,rfl⟩
    exact closure_minimal sub (hc.preimage (B k).continuous) (denseU y)

#print axioms n6FiniteSmoothingScalar
end Q484.PackSeven
