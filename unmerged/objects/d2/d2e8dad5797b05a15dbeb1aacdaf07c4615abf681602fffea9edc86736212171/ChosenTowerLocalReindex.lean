import Q484.HeightFull.OrbitCoverCenterLines
import Q484.SignedFull.DirectPsiManyGeneratorPoint
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightGrid Q484.Upper Q484.Crystal
variable {B C I F : Type} [AddCommGroup B] [AddCommGroup C] [LinearOrder I] [Field F]
    {N d : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (aff : B ≃+ C) (lab : killedBy N B ≃+ ZMod N × ZMod N)

theorem chosenTowerReindexBase (v : Col I (PairIndex I) → ZMod N) (i : PsiAxis I) :
    aff (chosenGeneratorBase lab v i) =
      chosenGeneratorBase ((centerRestrict N aff).symm.trans lab) v i := by
  rcases i with i | (i | i) <;> rfl

theorem chosenTowerLocalReindex (ix : Fin d ≃ Col I (PairIndex I))
    (coord : B → Fin 3 → F) (coord' : C → Fin 3 → F)
    (h : ∀ T : killedBy N B, coord T.val = coord' (aff T.val))
    (root : ZMod N → F) (w : Multiplicative (Fin d → ZMod N)) :
    let lab' := (centerRestrict N aff).symm.trans lab
    (∀ i : PsiAxis I, aff (chosenManyGeneratorBase (fun _ => lab) (w.toAdd ∘ ix.symm) i) =
      chosenManyGeneratorBase (fun _ => lab') (w.toAdd ∘ ix.symm) i) ∧
    chosenManyGeneratorPoint ix (fun _ => lab) (fun _ => coord) root w =
      chosenManyGeneratorPoint ix (fun _ => lab') (fun _ => coord') root w := by
  intro lab'
  refine ⟨fun i => chosenTowerReindexBase aff lab _ i, ?_⟩
  funext j
  rcases j with _ | (⟨i,r⟩ | _)
  · rfl
  · let v := w.toAdd ∘ ix.symm
    change coord (chosenGeneratorBase lab v i) r = coord' (chosenGeneratorBase lab' v i) r
    rw [← chosenTowerReindexBase aff lab v i]
    exact congrFun (h ⟨_,chosenGeneratorKilled lab v i⟩) r
  · rfl
theorem chosenTowerTorsionBase (e : killedBy N B ≃+ killedBy N C)
    (lab : killedBy N B ≃+ ZMod N × ZMod N)
    (v : Col I (PairIndex I) → ZMod N) (i : PsiAxis I) :
    (e ⟨chosenGeneratorBase lab v i,chosenGeneratorKilled lab v i⟩).val =
      chosenGeneratorBase (e.symm.trans lab) v i := by
  rcases i with i | (i | i) <;> rfl

theorem chosenTowerTorsionReindex (e : killedBy N B ≃+ killedBy N C)
    (lab : killedBy N B ≃+ ZMod N × ZMod N) (ix : Fin d ≃ Col I (PairIndex I))
    (coord : B → Fin 3 → F) (coord' : C → Fin 3 → F)
    (h : ∀ T : killedBy N B, coord T.val = coord' (e T).val)
    (root : ZMod N → F) (w : Multiplicative (Fin d → ZMod N)) :
    let lab' := e.symm.trans lab
    chosenManyGeneratorPoint ix (fun _ => lab) (fun _ => coord) root w =
      chosenManyGeneratorPoint ix (fun _ => lab') (fun _ => coord') root w := by
  intro lab'
  funext j
  rcases j with _ | (⟨i,r⟩ | _)
  · rfl
  · let v := w.toAdd ∘ ix.symm
    change coord (chosenGeneratorBase lab v i) r = coord' (chosenGeneratorBase lab' v i) r
    rw [← chosenTowerTorsionBase e lab v i]
    exact congrFun (h ⟨_,chosenGeneratorKilled lab v i⟩) r
  · rfl
#print axioms chosenTowerTorsionBase
#print axioms chosenTowerTorsionReindex
#print axioms chosenTowerReindexBase
#print axioms chosenTowerLocalReindex
end Q484.Signed.Direct
