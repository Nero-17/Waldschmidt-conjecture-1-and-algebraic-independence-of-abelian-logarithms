import Q484.JointCrystal.CurveBoxTargets
import Q484.CompareFull.PrincipalInverse
import Q484.Smooth.GlobalBothCoefficient
namespace Q484.JointCrystal
open Q484.Readout Q484.Smooth Q484.Compression Q484.Stopping Q484.Tensor Q484.Crystal
open scoped Classical
open Q484.Corners Q484.Upper Q484.Height Q484.General
set_option quotPrecheck false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 8192
variable {β κ : Type} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] {d k m : ℕ}
local notation "P" => ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
local notation "F" => collapsedFull P (Fin k → β)

theorem manyNodeWindowDirection (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (h : (Fin k → Fin d) → ℂ) (e : (Fin k → Fin d) ≃ κ)
    (coord : Fin m ≃ ↥F × κ) (y : κ → ℂ)
    (hy : ∀ g, globalFullTransform M h g = y (e g)) :
    globalDirectionValue M h e coord =
      (fun r i => if (coord i).1 = r then y (coord i).2 else 0) := by
  funext r i
  simp only [globalDirectionValue,hy,Equiv.apply_symm_apply]

theorem curveNodeWindowDirection {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))]
    (h : Fin d ≃ Col I (PairIndex I)) (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (mark : MarkIndex I (PairIndex I) → ℂ) (c : Cross I (PairIndex I) ℂ)
    (coord : Fin m ≃ ↥F × (Fin k → Col I (PairIndex I))) :
    globalDirectionValue (fun _ : Fin k => curveBoxBasis h U B mark c)
      (pureCoordinates k (jetDirection I (PairIndex I) ℂ ∘ h))
      (Equiv.arrowCongr (Equiv.refl (Fin k)) h) coord =
      (fun r i => if (coord i).1 = r then tensorPower k (rawFrame U B mark) (coord i).2 else 0) :=
  manyNodeWindowDirection _ _ _ coord _ (curveBoxSample h U B mark c)
#print axioms manyNodeWindowDirection
#print axioms curveNodeWindowDirection
end Q484.JointCrystal
