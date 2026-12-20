import Q484.JointCrystal.ManyNodeActualPerm
import Q484.JointCrystal.ManyNodeCenterJet
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Readout Q484.Upper Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {I Γ : Type} [Group Γ] [LinearOrder I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  {N d : ℕ} [NeZero N]
  {Y A D : Type} [AddCommGroup Y] [AddCommGroup A] [AddCommGroup D]
  [DistribMulAction Γ Y] [DistribMulAction Γ A] [DistribMulAction Γ D]
  (h : Fin d ≃ Col I (PairIndex I))
  (P Q : Y) (hQ : N • Q = P) (fixed : ∀ g : Γ, g • P = P)
  (b : killedBy N Y ≃+ TorsionCoords I N)
  (β₀ : killedBy N D ≃+ ZMod N × ZMod N) (β : killedBy N A ≃+ ZMod N × ZMod N)
theorem manyNodeCenterTranslate (g : Γ) (x : Fin d → ZMod N) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    orbitMarkedPoint Q b (curveBoxTransport M.val M.isUnit x ∘ h.symm) =
      g • orbitMarkedPoint Q b (x ∘ h.symm) := by
  intro ρ M
  let y := curveBoxTransport M.val M.isUnit x
  have hy : y ∘ h.symm = ρ g (x ∘ h.symm) := by
    have hh := curveBoxTransport_col h ρ g (x ∘ h.symm)
    rw [show (x ∘ h.symm) ∘ h = x from funext fun j => congrArg x (h.symm_apply_apply j)] at hh
    funext j
    exact (congrFun hh (h.symm j)).trans (congrArg (ρ g (x ∘ h.symm)) (h.apply_symm_apply j))
  let decode := curveModelDecode N P Q hQ b β₀ β
  have hd : decode (y ∘ h.symm) = curveModelTranslate N P fixed g (decode (x ∘ h.symm)) := by
    rw [hy]
    exact curveModelDecode_act N P Q hQ fixed b β₀ β g _
  have hm := congrArg (fun z => curveModelMarked N P z.1) hd
  change curveModelMarked N P (decode (y ∘ h.symm)).1 =
    curveModelMarked N P (markedTranslate N P fixed g (decode (x ∘ h.symm)).1) at hm
  rw [← curveModelMarked_act] at hm
  have marked (z : Col I (PairIndex I) → ZMod N) :
      curveModelMarked N P (decode z).1 = orbitMarkedPoint Q b z :=
    curveModelMarked_coordinates P Q hQ (columnSplit I N z).1.1 (b.symm (columnSplit I N z).1.2)
  rw [marked,marked] at hm
  exact hm
#print axioms manyNodeCenterTranslate
end
end Q484.JointCrystal
