import Q484.Main.Waldschmidt
import Q484.Spectral.SJActualInjective23

namespace Q484.Main
open Q484.Spectral Q484.Tensor Q484.OneEquation Q484.Geometry Q484.Rank
open Q484.Crystal.NeroFirstCopy

/-- Use the very plane supplied by the spectral construction at every prime. -/
theorem eq4_actual_logarithms (refs : LogarithmReferences)
    (source : n7PositiveExtension)
    (boundary : sjATG71N7 n6CompleteTargets)
    (raw : ProbeGlobalCost) (plane : SJPlaneN7 raw) :
    allPlacesUniversalLogarithm ∧ allPlacesAbelianLogarithm := by
  have sub : n6CatTargets ⊆ ordinaryTargets := by
    intro T ht
    obtain ⟨_, _, _, metric, geo⟩ := ht.2
    exact ⟨ht.1, Q484.Unnumbered.planeExtensionN6 T metric
      (Q484.Unnumbered.catPlaneN6 geo)⟩
  have flux : fixedTerminalFlux ordinaryTargets := terminalFlux_of_unit n6CatTargets sub
    (n6CanonicalFlux (n6CanonicalExtension (n7GeometrySourceExtension
      (n7ATGExtension source))) (sjBoundaryOfATG71N7 boundary))
  exact logarithms_all_places refs ordinaryTargets (fun _ ht => ht.1)
    (fun _ ht => ht.2) flux (probeEuclideanTarget (sjZeroCostN7 raw))
    (sjPlaneOrdN7 plane) id (fun _ _ => rfl)

end Q484.Main
