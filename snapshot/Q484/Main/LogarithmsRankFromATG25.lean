import Q484.Spectral.ATGTriangle25
import Q484.Boundary25.Flux

namespace Q484.Spectral
open Q484.Tensor Q484.OneEquation

/-- The ordinary complex flat supplied by ATG Proposition 3.1,
Theorem 5.8 and the simultaneous extension at the start of Section 6.
The embedding need only preserve the Euclidean metric. -/
def atgComplexFlat25 : Prop :=
  ∃ T : ImageTarget, PositivePlacementData T ∧ ∃ p : ℝ × ℝ → T.Y,
    ∀ x y, T.dist (p x) (p y) = cartesianLength x y

theorem inputsFromATG25 (extension : atg33Placement25)
    (comparison : atg34Comparison25) (boundary : ATG58Boundary71Plane25)
    (flat : atgComplexFlat25) :
    fixedTerminalFlux ordinaryTargets ∧ ∃ cost, (probeEuclideanTarget cost).ordinary := by
  obtain ⟨T, data, p, hp⟩ := flat
  have pos : 0 < T.dist (p (0,0)) (p (1,0)) := by
    rw [hp]
    norm_num [cartesianLength]
  have ordinary := data.ordinary (positivePlacementSystems data _ _ pos)
  have sub : n6CatTargets ⊆ ordinaryTargets := by
    intro U hu
    obtain ⟨m,complete,point,metric,geo⟩ := hu.2
    exact ⟨hu.1,Q484.Unnumbered.planeExtensionN6 U metric
      (Q484.Unnumbered.catPlaneN6 geo)⟩
  exact spectralInputs_of_unit n6CatTargets sub
    (n6CanonicalFlux (n6CanonicalExtension (n7GeometrySourceExtension
      (n7ATGExtension (extensionFromATG25 extension comparison))))
      (sjBoundaryOfATG71N7 (sjATG71_of_plane25 boundary)))
    ⟨T,ordinary,p,hp⟩

#print axioms inputsFromATG25
end Q484.Spectral


