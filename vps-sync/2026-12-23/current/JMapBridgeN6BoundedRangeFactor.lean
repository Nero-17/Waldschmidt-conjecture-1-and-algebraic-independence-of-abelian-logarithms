import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace Q484.Projection

/- N6Kodaira, TeX 854. At the correction step of n6SmoothCoreCorrection
used for n6SpectralSmoothingOperator, take d to be the core differential
and r the orthogonal remainder of the same core section. The spectral
estimate must supply bound with the actual inverse square-root constant.
This constructs the bounded correction directly, without a smoothing
commutator. The core remainder and its estimate remain geometric inputs.
LinearMap.extendOfNorm descends via compLeftInverse (quotKerEquivRange)
before extending, so d need not be injective. -/
theorem n6BoundedRangeFactor {E H U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (d : E →ₗ[ℝ] H) (r : E →ₗ[ℝ] U) (C : ℝ) (hC : 0 ≤ C)
    (bound : ∀ u, ‖r u‖ ≤ C * ‖d u‖) :
    ∃ T : H →L[ℝ] U, (∀ u, T (d u) = r u) ∧ ‖T‖ ≤ C := by
  let K := (LinearMap.range d).topologicalClosure
  let e : E →ₗ[ℝ] K := d.codRestrict K (fun u =>
    (LinearMap.range d).le_topologicalClosure (LinearMap.mem_range_self d u))
  have hd : DenseRange e := by
    intro x
    apply closure_subtype.mpr
    rw [← Set.range_comp]
    exact x.property
  have hb : ∀ u, ‖r u‖ ≤ C * ‖e u‖ := bound
  let A : K →L[ℝ] U := r.extendOfNorm e
  refine ⟨A.comp K.orthogonalProjectionOnto, ?_, ?_⟩
  · intro u
    change A (K.orthogonalProjectionOnto (e u : H)) = r u
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := K) (e u)]
    exact LinearMap.extendOfNorm_eq (f := r) hd ⟨C, hb⟩ u
  · apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro y
    exact (LinearMap.norm_extendOfNorm_apply_le hd C hb (K.orthogonalProjectionOnto y)).trans
      (mul_le_mul_of_nonneg_left (K.norm_orthogonalProjectionOnto_apply_le y) hC)

#print axioms n6BoundedRangeFactor
end Q484.Projection
