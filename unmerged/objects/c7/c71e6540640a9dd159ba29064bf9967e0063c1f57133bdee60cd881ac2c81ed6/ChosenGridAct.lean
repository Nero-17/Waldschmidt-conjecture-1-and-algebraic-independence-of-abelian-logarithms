import Q484.HeightFull.OrbitBaseJetGrid
import Q484.HeightComplex.BadOpen
import Q484.HeightFull.ChosenTransportArguments
namespace Q484.Height
open Q484.Upper Q484.Crystal Q484.Mixed Q484.FourierCut Q484.HeightGrid
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ κ) (B A : CoordinateAut κ N)
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem chosenGridColumns (x : G) :
    (orbitGridPerm e B x).toAdd ∘ e.symm = B (x.toAdd ∘ e.symm) := by
  change (B (x.toAdd ∘ e.symm) ∘ e) ∘ e.symm = _
  rw [Function.comp_assoc, e.self_comp_symm, Function.comp_id]

theorem chosenGridAct (x : G) :
    orbitGridPerm e A (orbitGridPerm e B x) = orbitGridPerm e (B.trans A) x := by
  change Multiplicative.ofAdd (A ((orbitGridPerm e B x).toAdd ∘ e.symm) ∘ e) = _
  rw [chosenGridColumns]
  rfl

theorem chosenGridCenter (x : G) :
    let v := (B.trans A) (x.toAdd ∘ e.symm)
    hpComplexCenter (orbitGridPerm e A (orbitGridPerm e B x)) =
      fun j => (gridPoint (residuePoint (v ∘ e)) j : ℂ) := by
  rw [chosenGridAct]
  rfl

theorem chosenGridLift (x : G) :
    hpComplexCenter (orbitGridPerm e B x) ∘ e.symm =
      fun i => ((B (x.toAdd ∘ e.symm) i).val : ℂ) / (N:ℂ) := by
  funext i
  change Complex.ofReal (((((orbitGridPerm e B x).toAdd ∘ e.symm) i).val : ℝ) / (N:ℝ) : ℝ) = _
  rw [chosenGridColumns]
  simp

#print axioms chosenGridAct
#print axioms chosenGridCenter
#print axioms chosenGridLift
end
end Q484.Height

