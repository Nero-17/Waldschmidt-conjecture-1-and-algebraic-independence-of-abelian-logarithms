import Q484.SignedFull.DirectPsiRawManyEndpoint
import Q484.SignedFull.DirectPsiManyActualShiftAt
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height Q484.Upper Q484.Crystal
open scoped Classical
variable {I F : Type} [LinearOrder I] [Fintype I] [Field F] [CharZero F]
    [Fintype (PairIndex I)] [DecidableEq (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    {B : PsiAxis I → Type} [∀ i, AddCommGroup (B i)]
    (β : ∀ i, killedBy N (B i) ≃+ ZMod N × ZMod N)
    (coord : ∀ i, B i → Fin 3 → F) (root : ZMod N → F)
local notation "G" => Multiplicative (Fin d → ZMod N)
theorem rawPsiManyCoord_shift (y w : G)
    (ha : (columnSplit I N (w.toAdd ∘ e.symm)).1.1 = (columnSplit I N (y.toAdd ∘ e.symm)).1.1)
    (hp : (columnSplit I N (w.toAdd ∘ e.symm)).2 = (columnSplit I N (y.toAdd ∘ e.symm)).2)
    (n : ℕ) (g₂ : PsiAxis I → F) (c t : I → F) (row col : PairIndex I → I)
    (u : I → Fin 3 → F) (ρ : PairIndex I → Bool → F)
    {L : PsiAxis I → Type} (axis : Sigma L ≃ PairIndex I) :
    rawPsiManyCoord (chosenManyGeneratorPoint e β coord root y) n g₂ c t row col e u ρ axis =
    rawPsiManyCoord (chosenManyGeneratorPoint e β coord root w) n g₂ c t row col e u ρ axis := by
  have he : rawPsiPoint (chosenManyGeneratorPoint e β coord root y) c row col u ρ =
      rawPsiPoint (chosenManyGeneratorPoint e β coord root w) c row col u ρ := by
    funext j
    rcases j with ((a | (⟨i|i,r⟩ | ⟨j,b⟩)) | j)
    · simp only [rawPsiPoint,chosenManyGeneratorPoint,ha]
    · rfl
    · cases i <;> simp only [rawPsiPoint,chosenManyGeneratorPoint,chosenManyGeneratorBase,
        chosenGeneratorBase,Sum.elim_inr,Sum.elim_inl,orbitPurePoint,hp]
    · rfl
    · rfl
  funext j k
  unfold rawPsiManyCoord
  rw [he]
#print axioms rawPsiManyCoord_shift
end Q484.Signed.Direct
