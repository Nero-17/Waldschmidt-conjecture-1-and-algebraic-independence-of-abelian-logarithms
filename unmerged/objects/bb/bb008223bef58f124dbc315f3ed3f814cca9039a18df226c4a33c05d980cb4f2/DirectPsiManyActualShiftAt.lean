import Q484.HeightFull.ChosenActualShiftAt
import Q484.SignedFull.DirectPsiManyCoordLabel
namespace Q484.Height
open Q484.HeightGrid Q484.Signed.Direct Q484.CrystalFull Q484.Upper Q484.Crystal
variable {I : Type} [LinearOrder I] {d N : ℕ} [NeZero N]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (ix : Fin d ≃ Col I (PairIndex I))
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem chosenManyActualShiftAt {V E : Type} [AddCommGroup E]
    {A : V → Type} [∀ v, AddCommGroup (A v)]
    (basis : killedBy N E ≃+ TorsionCoords I N) (Q : E)
    {B D : PsiAxis I → Type} [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (D i)]
    (a : ∀ i, killedBy N (B i) ≃+ killedBy N (D i))
    (β : ∀ i, killedBy N (B i) ≃+ ZMod N × ZMod N)
    (base : ∀ i : I, E →+ B (.inl i))
    (hb : ∀ x i, base i (basis.symm x).val = ((β (.inl i)).symm (x.1 i)).val)
    (ι : ∀ v, E →+ A v) (q : ∀ v, A v)
    (hQ : ∀ v, N • ι v Q = N • q v)
    (hs : ∀ v, Function.Surjective (torsionProjection N (ι v))) :
    ∃ shift : V → Equiv.Perm G,
      (∀ v, ∃ T : CoordinateAut (Col I (PairIndex I)) N, shift v = orbitGridPerm ix T) ∧
      ∀ v (y : G),
        let z := columnSplit I N (y.toAdd ∘ ix.symm)
        let w := columnSplit I N ((shift v y).toAdd ∘ ix.symm)
        w.1.1 = z.1.1 ∧ w.2 = z.2 ∧
        (ι v (orbitMarkedPoint Q basis (y.toAdd ∘ ix.symm)) =
          w.1.1.val • q v + ι v (basis.symm w.1.2).val) ∧
        let β' := fun i => (a i).symm.trans (β i)
        let T := fun i => jetLabelPoint (a i) (chosenManyGeneratorBase β' ((shift v y).toAdd ∘ ix.symm) i)
        (∀ i, T (.inl i) = base i (basis.symm w.1.2).val) ∧
        (∀ j, T (.inr j) = chosenManyGeneratorBase β (y.toAdd ∘ ix.symm) (.inr j)) := by
  obtain ⟨shift,hshift,h⟩ := chosenActualShiftAt ix basis Q ι q hQ hs
  refine ⟨shift,hshift,?_⟩
  intro v y z w
  obtain ⟨ha,hp,hw⟩ := h v y
  refine ⟨ha,hp,hw,?_⟩
  intro β' T
  constructor
  · intro i
    exact (psiManyCoord_base_label a β _ (.inl i)).trans (hb w.1.2 i).symm
  · intro j
    refine (psiManyCoord_base_label a β _ (.inr j)).trans ?_
    rcases j with j|j <;>
      simp only [chosenManyGeneratorBase,chosenGeneratorBase,Sum.elim_inr,Sum.elim_inl,
        orbitPurePoint,hp]
#print axioms chosenManyActualShiftAt
end Q484.Height
