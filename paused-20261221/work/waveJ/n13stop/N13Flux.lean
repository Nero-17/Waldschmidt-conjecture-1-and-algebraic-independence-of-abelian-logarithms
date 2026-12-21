import JLNSevenPlane

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.Crystal.NeroFirstCopy
open CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj

theorem n13FluxLogarithms (refs : ClassicalReferences)
    (source : n7PositiveExtension) (boundary : sjATG71N7 n6CompleteTargets)
    (flat : atgComplexFlat25) :
    fixedTerminalFlux ordinaryTargets ∧
    allPlacesUniversalLogarithm ∧ allPlacesAbelianLogarithm := by
  obtain ⟨flux, cost, ordinary⟩ := firstSpectrumActualInjective23 source boundary
    (sjPlaneExistsFromATG484 flat)
  refine ⟨flux, ?_⟩
  exact logarithms_all_places refs.inputs ordinaryTargets
    (fun _ h => h.1) (fun _ h => h.2) flux (probeEuclideanTarget cost)
    ordinary id (fun _ _ => rfl)

#print axioms n13FluxLogarithms
end Q484.Main
