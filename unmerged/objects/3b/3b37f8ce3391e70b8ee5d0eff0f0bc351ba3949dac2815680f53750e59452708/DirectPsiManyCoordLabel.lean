import Q484.SignedFull.DirectPsiManyGeneratorPoint
import Q484.SignedFull.DirectPsiManyCoord

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height Q484.CrystalFull Q484.Crystal Q484.Upper Q484.FourierCut
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {N : ℕ} {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (e : killedBy N G ≃+ killedBy N H) (β₀ : killedBy N G ≃+ ZMod N × ZMod N)

theorem psiManyCoord_label (z : ZMod N × ZMod N) :
    jetLabelPoint e (((e.symm.trans β₀).symm z).val) = (β₀.symm z).val := by
  rw [jetLabelPoint_val e _ ((e.symm.trans β₀).symm z).property]
  exact congrArg Subtype.val (e.symm_apply_apply (β₀.symm z))

variable {I : Type} [LinearOrder I] [NeZero N]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {V U : PsiAxis I → Type} [∀ i, AddCommGroup (V i)] [∀ i, AddCommGroup (U i)]
    (eqv : ∀ i, killedBy N (V i) ≃+ killedBy N (U i))
    (β : ∀ i, killedBy N (V i) ≃+ ZMod N × ZMod N)

theorem psiManyCoord_base_label (w : Col I (PairIndex I) → ZMod N) (i : PsiAxis I) :
    jetLabelPoint (eqv i)
      (chosenManyGeneratorBase (fun t => (eqv t).symm.trans (β t)) w i) =
      chosenManyGeneratorBase β w i := by
  rcases i with i | (i|i)
  · exact psiManyCoord_label _ _ ((columnSplit I N w).1.2.1 i)
  · exact psiManyCoord_label _ _ ((columnSplit I N w).2.2 0 i,(columnSplit I N w).2.2 1 i)
  · exact psiManyCoord_label _ _ ((columnSplit I N w).2.1 0 i,(columnSplit I N w).2.1 1 i)

theorem psiManyCoord_point_label {F k : Type} [Field F] [Field k] [DecidableEq F] [DecidableEq k]
    (E : PsiAxis I → WeierstrassCurve F) (D : PsiAxis I → WeierstrassCurve k)
    (a : ∀ i, killedBy N (E i).toAffine.Point ≃+ killedBy N (D i).toAffine.Point)
    (β₀ : ∀ i, killedBy N (E i).toAffine.Point ≃+ ZMod N × ZMod N)
    (b : ∀ i, (D i).toAffine.Point → F) (root : ZMod N → F)
    {d : ℕ} (re : Fin d ≃ Col I (PairIndex I)) (y : Multiplicative (Fin d → ZMod N))
    (i : PsiAxis I) (r : Fin 3) :
    let w := y.toAdd ∘ re.symm
    let β' := fun t => (a t).symm.trans (β₀ t)
    let T := chosenManyGeneratorBase β' w i
    let x := affineCoords (E i).toAffine (chosenManyGeneratorBase β₀ w i) false
    let Y := affineCoords (E i).toAffine (chosenManyGeneratorBase β₀ w i) true
    chosenManyGeneratorPoint re β' (fun t => psiManyCoord (D t) (E t) (a t) (b t))
      root y (.inr (.inl (i,r))) =
      (if T = 0 then 0 else ![b i T,x+(E i).b₂/12,2*Y+(E i).a₁*x+(E i).a₃]) r := by
  intro w β' T x Y
  change psiManyCoord (D i) (E i) (a i) (b i) T r = _
  unfold psiManyCoord
  rw [show jetLabelPoint (a i) T = chosenManyGeneratorBase β₀ w i from
    psiManyCoord_base_label a β₀ w i]

#print axioms psiManyCoord_point_label
end
end Q484.Signed.Direct
