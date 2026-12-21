import JActualMilneCompleteFlux
import JDirectAppBoundary
namespace Q484.Spectral
open Q484.Tensor Q484.OneEquation Q484.Unnumbered20 Q484.ExtensionsFull Q484.Perimeter

theorem milnePricedBoundary (boundary : ATG58Boundary71Plane25) :
    n6PricedBoundary n6CompleteTargets :=
  sjBoundaryOfATG71N7 (sjATG71_of_plane25 boundary)

theorem milnePricedIntegral (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) :
    n6BoundaryIntegral completeOrdinaryTargetsN6 :=
  canonicalBoundaryIntegral1431
    (n6CanonicalExtension (n7GeometrySourceExtension
      (n7ATGExtension (extensionFromATG25 extension comparison))))
    (milnePricedBoundary boundary)

theorem milnePricedInputs (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) :
    (∀ T ∈ completeOrdinaryTargetsN6, T.ordinary) ∧
    (∀ T ∈ completeOrdinaryTargetsN6, T.kirszbraun) ∧
    fixedTerminalFlux completeOrdinaryTargetsN6 :=
  completeOrdinaryInputsN6 (milnePricedIntegral extension comparison boundary)

#print axioms milnePricedInputs
end Q484.Spectral
