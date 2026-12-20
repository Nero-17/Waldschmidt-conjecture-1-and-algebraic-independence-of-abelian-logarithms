import Q484.HeightFull.ChosenTowerLocal
import Q484.HeightComplex.RankJetActual
namespace Q484.Signed.Direct
open Q484.Upper Q484.Height Q484.HeightDisk Q484.Crystal Q484.HeightGrid Q484.Height.MarkedProjection
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 700000
theorem chosenTowerLocalJet {I F B K : Type} [LinearOrder I] [Field F] [CharZero F]
    [AddCommGroup B] [NormedField K] [CharZero K]
    {d N : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (e : Fin d ≃ Col I (PairIndex I))
    (lab : killedBy N B ≃+ ZMod N × ZMod N) (coordinates : B → Fin 3 → F)
    (root : ZMod N → F) (σ : F →+* K) (g : F) (w : Multiplicative (Fin d → ZMod N)) :
    let β := fun _ : PsiAxis I => lab
    let x := chosenManyGeneratorPoint e β (fun _ => coordinates) root w
    let P := fun i : I => chosenManyGeneratorBase β (w.toAdd ∘ e.symm) (.inl i)
    let X := fun i => initialX (σ (coordinates (P i) 1)) (σ (coordinates (P i) 2)) (σ (coordinates (P i) 0)) (σ g)
    let Y := fun i => initialY (σ (coordinates (P i) 1)) (σ (coordinates (P i) 2)) (σ (coordinates (P i) 0)) (σ g)
    let b := fun i => initialB (σ (coordinates (P i) 1)) (σ (coordinates (P i) 2)) (σ (coordinates (P i) 0)) (σ g)
    (∀ i, N • P i = 0) ∧ (∀ i, HJet (X i) (Y i) (b i) (σ g)) ∧
    (∀ i r, σ (x (directPsiAxis i r)) = ![b i 0,X i 0,Y i 0] r) := by
  intro β x P X Y b
  have h := fun i => initial_spec (σ (coordinates (P i) 1)) (σ (coordinates (P i) 2)) (σ (coordinates (P i) 0)) (σ g)
  refine ⟨fun i => chosenManyGeneratorKilled β (w.toAdd ∘ e.symm) (.inl i), fun i => (h i).1, ?_⟩
  intro i r
  fin_cases r
  · exact (h i).2.2.2.symm
  · exact (h i).2.1.symm
  · exact (h i).2.2.1.symm
#print axioms chosenTowerLocalJet
end Q484.Signed.Direct
