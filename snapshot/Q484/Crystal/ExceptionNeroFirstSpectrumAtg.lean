import Q484.HeightFull.N7ATGExtension
import Q484.Spectral.N7ATGBoundary
import Q484.Unnumbered.CatPlaneN6
import Q484.Spectral.UnitTerminalFlux

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation
set_option maxHeartbeats 2600000

theorem firstSpectrumAtg
    (completion : n6SpectralExtension {T | T.ordinary} n6CompleteTargets)
    (extension : n7PositiveExtension)
    (boundary : n6PricedBoundary {T | T.ordinary})
    (flat : ∃ T : ImageTarget, T.ordinary ∧ ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y) :
    fixedTerminalFlux ordinaryTargets ∧ ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary := by
  have ord : n6CatTargets ⊆ ordinaryTargets := by
    intro U hu
    obtain ⟨m,hcomplete,hne,metric,geo⟩ := hu.2
    exact ⟨hu.1, Q484.Unnumbered.planeExtensionN6 U metric (Q484.Unnumbered.catPlaneN6 geo)⟩
  exact spectralInputs_of_unit n6CatTargets ord
    (n6CanonicalFlux (n6CanonicalExtension (n7GeometrySourceExtension
      (n7ATGExtension extension))) (n7ATGBoundary completion boundary)) flat

#print axioms firstSpectrumAtg
end Q484.Crystal.NeroFirstCopy
