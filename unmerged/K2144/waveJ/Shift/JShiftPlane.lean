import Q484.Main.LogarithmsRankFromATG25
import Q484.OneEquation.OrdinaryTargets
import Q484.Tensor.ProbePlaneSeed

namespace Q484.OneEquation
open Q484.Spectral Q484.Tensor

theorem jShiftDataFromATG (flat : atgComplexFlat25) :
    ∀ S ∈ ordinaryTargets, ProbeTargetData S := by
  obtain ⟨T, data, p, hp⟩ := flat
  have pos : 0 < T.dist (p (0,0)) (p (1,0)) := by
    rw [hp]
    norm_num [cartesianLength]
  exact ordinary_data (probePlaneSeed T
    (data.ordinary (positivePlacementSystems data _ _ pos)) p hp)

end Q484.OneEquation
