import Q484.Tensor.ProbePlaneSeed
import Q484.OneEquation.OrdinaryTargets

namespace Q484.OneEquation
open Q484.Spectral Q484.Tensor

theorem u10_data_from_plane (T : ImageTarget) (ord : T.ordinary)
    (p : ℝ × ℝ → T.Y)
    (hp : ∀ x y, T.dist (p x) (p y) = cartesianLength x y) :
    ∀ S ∈ ordinaryTargets, ProbeTargetData S :=
  ordinary_data (probePlaneSeed T ord p hp)

end Q484.OneEquation
