import Q484.Tensor.ProbePlaneSeed
import Q484.OneEquation.OrdinaryTargets

namespace Q484.ReceivingFull
open Q484.Spectral Q484.Tensor Q484.OneEquation

/-- ATG, p.74, complex plane input. Allow any positive normalization
of its distance and remove the normalization before restricting costs. -/
theorem mixedCostOfComplexPlane (T : ImageTarget) (ord : T.ordinary)
    (p : ℂ → T.Y) (a : ℝ) (ha : 0 < a)
    (hp : ∀ z w, T.dist (p z) (p w) = a * ‖z - w‖) :
    ∃ cost, (probeEuclideanTarget cost).ordinary := by
  let z : ℝ × ℝ → ℂ := fun x => ⟨x.1, x.2⟩
  refine probePlaneSeed T ord (fun x => p ((a : ℂ)⁻¹ * z x)) ?_
  intro x y
  rw [hp, ← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  rw [Complex.norm_def, Complex.normSq_apply, cartesianLength]
  simp only [Complex.sub_re, Complex.sub_im, z, pow_two]

end Q484.ReceivingFull
