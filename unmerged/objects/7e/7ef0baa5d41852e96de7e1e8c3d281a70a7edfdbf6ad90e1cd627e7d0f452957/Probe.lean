import Q484.Main.LogarithmsRankFromATG25
import Q484.OneEquation.OrdinaryTargets

namespace Q484.Moving25
open Q484.Spectral Q484.Tensor Q484.OneEquation

/-- The four inputs of the moving comparison use one fixed target family
and the same Euclidean seed, independently of the grid and moving spaces. -/
theorem probeInputs25 (extension : atg33Placement25)
    (comparison : atg34Comparison25) (boundary : ATG58Boundary71Plane25)
    (plane : atgComplexFlat25) :
    (∀ T ∈ ordinaryTargets, ProbeTargetData T) ∧
    (∀ T ∈ ordinaryTargets, T.kirszbraun) ∧
    fixedTerminalFlux ordinaryTargets ∧
    ∃ cost, (probeEuclideanTarget cost).ordinary := by
  obtain ⟨flux, seed⟩ := inputsFromATG25 extension comparison boundary plane
  exact ⟨ordinary_data seed, fun _ h => h.2, flux, seed⟩

#print axioms probeInputs25
end Q484.Moving25
