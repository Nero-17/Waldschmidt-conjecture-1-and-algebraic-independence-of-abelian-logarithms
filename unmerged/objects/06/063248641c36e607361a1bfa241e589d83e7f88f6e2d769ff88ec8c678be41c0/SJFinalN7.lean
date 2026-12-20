import Q484.Spectral.SJFullSiteN7
import Q484.Spectral.SJBoundaryN7
import Q484.Unnumbered.CatPlaneN6
import Q484.Spectral.UnitTerminalFlux

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation
set_option maxHeartbeats 2600000

theorem firstSpectrumFullSiteN7

    (extension : sjFullSiteN7)
    (boundary : n6PricedBoundary {T | T.ordinary})
    (flat : ∃ T : ImageTarget, T.ordinary ∧ ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y) :
    fixedTerminalFlux ordinaryTargets ∧ ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary := by
  have ord : n6CatTargets ⊆ ordinaryTargets := by
    intro U hu
    obtain ⟨m,hcomplete,hne,metric,geo⟩ := hu.2
    exact ⟨hu.1, Q484.Unnumbered.planeExtensionN6 U metric (Q484.Unnumbered.catPlaneN6 geo)⟩
  exact spectralInputs_of_unit n6CatTargets ord
    (sjFluxN7 (sjFullExtensionN7 extension) boundary) flat

#print axioms firstSpectrumFullSiteN7
end Q484.Crystal.NeroFirstCopy
