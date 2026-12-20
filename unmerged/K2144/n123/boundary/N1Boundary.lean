import Q484.Boundary25.Flux
import Q484.Main.JointLogarithmsRank25

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.Crystal.NeroFirstCopy
open scoped Classical

/-- Apply the plane boundary theorem directly to the logarithm branch. -/
theorem n1LogarithmsOfPlaneBoundary (refs : ClassicalReferences)
    (source : n7PositiveExtension)
    (ref : ATG58Boundary71Plane25)
    (plane : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw) :
    allPlacesUniversalLogarithm ∧ allPlacesAbelianLogarithm := by
  obtain ⟨flux, cost, ordinary⟩ := firstSpectrumBoundary25 source ref plane
  exact logarithms_all_places refs.inputs ordinaryTargets
    (fun _ h => h.1) (fun _ h => h.2) flux (probeEuclideanTarget cost)
    ordinary id (fun _ _ => rfl)

#print axioms n1LogarithmsOfPlaneBoundary
end Q484.Main
