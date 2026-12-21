import JActualMilneCompletePullback
import JActualMilneFixedScale
import Q484.Spectral.TargetGeometry
namespace Q484.Spectral
open Real Filter Topology Q484.Tensor Q484.OneEquation Q484.Unnumbered20
open scoped Classical

theorem milneCompleteFlux (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) : fixedTerminalFlux completeOrdinaryTargetsN6 := by
  apply fixedOfUnitN6 completeOrdinaryTargetsN6
  exact n6CanonicalFlux (n6CanonicalExtension (n7GeometrySourceExtension
    (n7ATGExtension (extensionFromATG25 extension comparison))))
    (sjBoundaryOfATG71N7 (sjATG71_of_plane25 boundary))

theorem milneCompleteScale {S : Type} [Fintype S] [Nonempty S]
    (y : S → ℝ × ℝ) (origin : ℝ × ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ K d, terminalImage (targetImages completeOrdinaryTargetsN6) y K d → d ≤ T := by
  obtain ⟨T,hT,scale⟩ := milneFixedScale y origin
  refine ⟨T,hT,?_⟩
  rintro K d ⟨f,⟨U,hU,a,p,hf⟩,hn⟩
  exact scale K d ⟨f,⟨U,milneCompleteOrdinarySubset hU,a,p,hf⟩,hn⟩

theorem milneCompleteSweepScale {r : ℕ} [Nontrivial (Fin r)] (x : Fin r → ℝ × ℝ)
    (origin : ℝ × ℝ) (hx : Function.Injective x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ K d, terminalImage (targetImages completeOrdinaryTargetsN6)
      (Subtype.val : ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ × ℝ) K d → d ≤ T := by
  letI := sweepMesh_nontrivial_of_injective x origin hx hδ
  exact milneCompleteScale Subtype.val origin

end Q484.Spectral
