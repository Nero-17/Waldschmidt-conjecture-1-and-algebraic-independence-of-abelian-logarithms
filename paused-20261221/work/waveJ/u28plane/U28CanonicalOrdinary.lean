import Q484.Unnumbered20.BoundaryPaperN6
import Q484.Spectral.N6CanonicalFlux
import Q484.Main.EveryBasis

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Spectral Q484.OneEquation

theorem u28CatToOrdinary : n6CatTargets ⊆ ordinaryTargets := by
  intro T h
  refine ⟨h.1, ?_⟩
  obtain ⟨m, c, n, metric, geo⟩ := h.2
  exact Q484.Unnumbered.planeExtensionN6 T metric (Q484.Unnumbered.catPlaneN6 geo)

theorem u28OrdinaryFlux
    (extension : n6SpectralExtension n6CompleteTargets n6CatTargets)
    (boundary : n6PricedBoundary n6CompleteTargets) :
    fixedTerminalFlux ordinaryTargets := by
  apply fixedOfUnitN6 ordinaryTargets
  refine n6FluxRepresentatives n6CatTargets ordinaryTargets ?_
    (n6CanonicalFlux extension boundary)
  intro T hT S inst q
  exact ⟨T, u28CatToOrdinary hT, q, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

#print axioms u28CatToOrdinary
#print axioms u28OrdinaryFlux
end Q484.Unnumbered20
