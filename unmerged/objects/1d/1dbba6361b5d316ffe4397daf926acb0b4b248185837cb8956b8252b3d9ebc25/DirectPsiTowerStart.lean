import Q484.HeightFull.ChosenTowerLocalJet
import Q484.HeightComplex.RankJetActual
namespace Q484.Signed.Direct
open Q484.Upper Q484.Height Q484.HeightDisk Q484.Crystal Q484.HeightGrid Q484.Height.MarkedProjection
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 700000
theorem directPsiTowerStart {I F K : Type} [LinearOrder I] [Field F] [CharZero F]
    {B : PsiAxis I → Type} [∀ i, AddCommGroup (B i)] [NormedField K] [CharZero K]
    {d N : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (e : Fin d ≃ Col I (PairIndex I))
    (lab : ∀ i, killedBy N (B i) ≃+ ZMod N × ZMod N) (coordinates : ∀ i, B i → Fin 3 → F)
    (root : ZMod N → F) (σ : F →+* K) (g : PsiAxis I → F) (w : Multiplicative (Fin d → ZMod N)) :
    let β := lab
    let x := chosenManyGeneratorPoint e β coordinates root w
    let P := fun i : I => chosenManyGeneratorBase β (w.toAdd ∘ e.symm) (.inl i)
    let X := fun i => initialX (σ (coordinates (.inl i) (P i) 1)) (σ (coordinates (.inl i) (P i) 2)) (σ (coordinates (.inl i) (P i) 0)) (σ (g (.inl i)))
    let Y := fun i => initialY (σ (coordinates (.inl i) (P i) 1)) (σ (coordinates (.inl i) (P i) 2)) (σ (coordinates (.inl i) (P i) 0)) (σ (g (.inl i)))
    let b := fun i => initialB (σ (coordinates (.inl i) (P i) 1)) (σ (coordinates (.inl i) (P i) 2)) (σ (coordinates (.inl i) (P i) 0)) (σ (g (.inl i)))
    (∀ i, N • P i = 0) ∧ (∀ i, HJet (X i) (Y i) (b i) (σ (g (.inl i)))) ∧
    (∀ i r, σ (x (directPsiAxis i r)) = ![b i 0,X i 0,Y i 0] r) := by
  intro β x P X Y b

  have h := fun i : I => chosenTowerLocalJet e (lab (.inl i)) (coordinates (.inl i)) root σ (g (.inl i)) w
  exact ⟨fun i => (h i).1 i,fun i => (h i).2.1 i,fun i r => (h i).2.2 i r⟩
#print axioms directPsiTowerStart
end Q484.Signed.Direct
