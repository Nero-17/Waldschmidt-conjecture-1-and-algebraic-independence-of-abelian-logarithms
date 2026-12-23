import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

namespace Q484.PackSeven

/- N6Kodaira, TeX 842–881. In n6MomentCellJet.reps, apply this for each i
   with A = cells i, z = coord i, p = base i, K = K i. Supply the chart
   domain and representative, agreement at the sample and on the cell,
   differentiability and the actual derivative estimate. The weighted
   sum bound, growth and det are separate inputs of n6MomentCellJet. -/
theorem n6ChartDerivativeOscillation {X Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (z : X → Y) (A : Set X) (p : X) (D : Set Y)
    (conv : Convex ℝ D) (hp : z p ∈ D) (hA : Set.MapsTo z A D)
    (f : X → ℂ) (g : Y → ℂ)
    (agree : ∀ x ∈ A, f x = g (z x)) (base : f p = g (z p))
    (K : ℝ) (_hK : 0 ≤ K)
    (diff : ∀ y ∈ D, DifferentiableAt ℝ g y)
    (bound : ∀ y ∈ D, ‖fderiv ℝ g y‖ ≤ K) :
    ∀ x ∈ A, ‖f x - f p‖ ≤ K * dist (z x) (z p) := by
  intro x hx
  rw [agree x hx, base, dist_eq_norm]
  exact conv.norm_image_sub_le_of_norm_fderiv_le diff bound hp (hA hx)

#print axioms n6ChartDerivativeOscillation
end Q484.PackSeven
