import Q484.Main.LogarithmsRankFromATG25
namespace Q484.Spectral
open Q484.Tensor Q484.OneEquation

theorem n3Flux (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25) :
    fixedTerminalFlux ordinaryTargets ∧
    (∃ cost, (probeEuclideanTarget cost).ordinary) ∧
    (∀ T ∈ ordinaryTargets, ProbeTargetData T) ∧
    chamberLegFluxLaw (targetImages ordinaryTargets) := by
  obtain ⟨flux, seed⟩ := inputsFromATG25 extension comparison boundary plane
  exact ⟨flux, seed, ordinary_data seed,
    chamberLegFlux_of_terminal ordinaryTargets (fun _ h => h.1)
      (fun _ h => h.2.extension) flux⟩

#print axioms n3Flux
end Q484.Spectral
