import JActualMilneCompleteFlux
import Q484.Spectral.TargetGeometry

namespace Q484.Spectral
open Real Q484.Tensor Q484.OneEquation
open Q484.Unnumbered20
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1800000

theorem actualCompleteMeshLift29 {r : ℕ} [Nontrivial (Fin r)]
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hx : Function.Injective x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ {R : ℕ} {J : Type} [Fintype J] (P : J → FixedPorts r R)
      (hR : 0 < R) K d, terminalImage (targetImages completeOrdinaryTargetsN6)
        (Subtype.val : ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ × ℝ) K d →
      ∃ (H : OrdinarySystem ↥(latticeLocations P))
        (Q : (Fin r → Fin R) → OrdinarySystem (Fin r))
        (t : (Fin r → Fin R) → ℝ) (a : ℝ), 0 ≤ a ∧ d ∈ Set.Icc (0:ℝ) T ∧
        (∀ o, terminalImage (targetImages completeOrdinaryTargetsN6) x (Q o) (t o)) ∧
        (∀ o (B : (∀ s, latticeBlockAlphabet P s) → ℂ), B ≠ 0 →
          a * (log (H.placed (latticeLocation P o) (latticeBlockAlphabet P) B) / log 2) ≤
            t o * (log ((Q o).value (latticeBlockAlphabet P) B) / log 2) / R) ∧
        (∀ U : (∀ y, latticeBoundaryAlphabet P y) → ℂ, U ≠ 0 →
          d * (log (K.placed (latticeMeshMap P x origin hR hδ) (latticeBoundaryAlphabet P) U) / log 2) ≤
            a * (log (H.value (latticeBoundaryAlphabet P) U) / log 2) +
              latticeMeshLoss P x origin hR hδ) := by
  obtain ⟨T,hT,scale⟩ := milneCompleteSweepScale x origin hx hδ
  refine ⟨T,hT,?_⟩
  intro R J _ P hR K d hadm
  have hd := scale K d hadm
  obtain ⟨f,hf,normal⟩ := hadm
  have geom := targetGeometry completeOrdinaryTargetsN6 (fun _ h => h.1)
  letI := latticeLocations_nontrivial P hR
  obtain ⟨H,a,source⟩ := geom.normal f hf _ (latticePhysical P x origin)
  have tile := fun o : Fin r → Fin R => geom.normal _ (geom.tile f hf x origin o hR) _ x
  choose Q t localNormal using tile
  refine ⟨H,Q,t,a,source.nonneg,⟨normal.nonneg,hd⟩,?_,?_,?_⟩
  · exact fun o => ⟨_,geom.tile f hf x origin o hR,localNormal o⟩
  · exact fun o => probeRescale P x origin hR f.cost H a source o (Q o) (t o) (localNormal o)
  · exact probeMovement P x origin hR hδ H a K d f.cost f.move source.value
      (normal.placed (latticeMeshMap P x origin hR hδ))

#print axioms actualCompleteMeshLift29
end Q484.Spectral
