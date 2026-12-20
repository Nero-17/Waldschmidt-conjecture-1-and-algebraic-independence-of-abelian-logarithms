import Q484.SignedFull.DirectPsiOrbitRecvFamily
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Signed.Direct
variable {I G : Type} [LinearOrder I] [AddCommGroup G] {d N : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
    {B : PsiAxis I → Type} [∀ i, AddCommGroup (B i)]
    (β : ∀ i, killedBy N (B i) ≃+ ZMod N × ZMod N)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    {H : I → Type} [∀ i, AddCommGroup (H i)] (row : ∀ i, G →+ H i)
    (ι : ∀ i : I, B (.inl i) →+ H i)
    (Q : G)
local notation "Y" => Multiplicative (Fin d → ZMod N)

def rankFamilyGood (y : Fin d → ZMod N) : Prop :=
  ∀ i, row i (orbitMarkedPoint Q basis (y ∘ e.symm)) ≠ 0

theorem rankFamilyGood_shift
    (ht : ∀ (a : TorsionCoords I N) (i : I),
      row i (basis.symm a).val = ι i ((β (.inl i)).symm (a.1 i)).val)
    (r : I → ZMod N × ZMod N) (hq : ∀ i, row i Q = ι i ((β (.inl i)).symm (r i)).val)
    (c : PairIndex I → ZMod N) (f : (I → ZMod N × ZMod N) → PairIndex I → ZMod N)
    (y : Y) :
    let w := rankArchShift e r c (fun _ a _ => f a) y
    let T := fun i => chosenManyGeneratorBase β (w.toAdd ∘ e.symm) (.inl i)
    (columnSplit I N (w.toAdd ∘ e.symm)).1.1 = (columnSplit I N (y.toAdd ∘ e.symm)).1.1 ∧
    (columnSplit I N (w.toAdd ∘ e.symm)).2 = (columnSplit I N (y.toAdd ∘ e.symm)).2 ∧
    (∀ i, row i (orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)) = ι i (T i)) ∧
    (rankFamilyGood e basis row Q y.toAdd ↔ ∀ i, ι i (T i) ≠ 0) ∧
    (rankFamilyGood e basis row Q y.toAdd → ∀ i, T i ≠ 0) := by
  intro w T
  have h := rankArchShift_split e r c (fun _ a _ => f a) y
  have hh := rankFamilyRow_shift e β basis row ι ht Q r hq c f y
  refine ⟨by unfold w; rw [rankArchShift_split],by unfold w; rw [rankArchShift_split],hh,?_,?_⟩
  · exact forall_congr' fun i => not_congr (congrArg (· = 0) (hh i))
  · intro good i hz
    exact good i ((hh i).trans ((congrArg (ι i) hz).trans (map_zero _)))

theorem rankFamilyGood_except {S : Type} (except : S → Finset Y)
    (h : ∀ s y, y ∉ except s → ∀ i, row i (orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)) ≠ 0) :
    (∀ s y, y ∉ except s → rankFamilyGood e basis row Q y.toAdd) ∧
    (∀ y : Y, rankFamilyGood e basis row Q y.toAdd →
      ∀ j : PairIndex I, row j.val.1 (orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)) ≠ 0) :=
  ⟨h,fun _ hy j => hy j.val.1⟩
#print axioms rankFamilyGood_shift
#print axioms rankFamilyGood_except
end Q484.HeightGrid

