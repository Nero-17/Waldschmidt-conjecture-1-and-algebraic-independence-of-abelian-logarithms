import JActualMilneTerminalLimit
import Q484.Spectral.NetworkLawImages
namespace Q484.Spectral
open Real Filter Topology MeasureTheory Q484.Tensor Q484.OneEquation
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1400000

theorem milneFixedScale {S : Type} [Fintype S] [Nonempty S]
    (y : S → ℝ × ℝ) (origin : ℝ × ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ K d, terminalImage (targetImages ordinaryTargets) y K d → d ≤ T := by
  refine ⟨max 0 (∑ i : S, cartesianLength origin (y i) *
    (log (Fintype.card (i ∈ (Set.univ : Set S) → ZMod 2)) / log 2)),le_max_left _ _,?_⟩
  rintro K d ⟨f,⟨U,hu,a,p,hf⟩,normal⟩
  refine (probeMeshScale f y origin normal ?_).trans (le_max_right _ _)
  rw [hf.value]
  change a * U.cost S (fun _ => p origin) (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
    (fullDiagonal Set.univ (ZMod 2)) = 0
  rw [hu.1.collapse S (p origin) _ _ (fullDiagonal_ne_zero _ _), mul_zero]

theorem milneSweepScale {r : ℕ} [Nontrivial (Fin r)] (x : Fin r → ℝ × ℝ)
    (origin : ℝ × ℝ) (hx : Function.Injective x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ K d, terminalImage (targetImages ordinaryTargets)
      (Subtype.val : ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ × ℝ) K d → d ≤ T := by
  letI := sweepMesh_nontrivial_of_injective x origin hx hδ
  exact milneFixedScale Subtype.val origin

end Q484.Spectral
