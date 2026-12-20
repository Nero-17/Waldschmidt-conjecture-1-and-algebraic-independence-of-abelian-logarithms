import Q484.HeightFull.ChosenTowerLocalJet
namespace Q484.Signed.Direct
open Q484.Upper Q484.Height Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
theorem chosenTowerLocalNZ {I B G₀ : Type} [LinearOrder I] [Fintype I]
    [AddCommGroup B] [AddCommGroup G₀]
    {d N : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (e : Fin d ≃ Col I (PairIndex I))
    (lab : killedBy N B ≃+ ZMod N × ZMod N)
    (Q : G₀) (basis : killedBy N G₀ ≃+ TorsionCoords I N)
    {H : I → Type} [∀ i, AddCommGroup (H i)] (proj : ∀ i, G₀ →+ H i) (ι : ∀ i : I, B →+ H i)
    {ok : (Fin d → ZMod N) → Prop}
    (nz : ∀ y₀ : Multiplicative (Fin d → ZMod N), ok y₀.toAdd → ∀ j : PairIndex I,
      proj j.val.1 (orbitMarkedPoint Q basis (y₀.toAdd ∘ e.symm)) ≠ 0)
    (shift : Equiv.Perm (Multiplicative (Fin d → ZMod N)))
    (hs : ∀ y₀ i, proj i (orbitMarkedPoint Q basis (y₀.toAdd ∘ e.symm)) =
      ι i (chosenManyGeneratorBase (fun _ : PsiAxis I => lab) ((shift y₀).toAdd ∘ e.symm) (.inl i)))
    (y₀ : Multiplicative (Fin d → ZMod N)) (hy : ok y₀.toAdd) (i : I) :
    chosenManyGeneratorBase (fun _ : PsiAxis I => lab) ((shift y₀).toAdd ∘ e.symm) (.inl i) ≠ 0 := by
  intro he
  have h : proj i (orbitMarkedPoint Q basis (y₀.toAdd ∘ e.symm)) ≠ 0 :=
    nz y₀ hy ⟨(i,i),le_rfl⟩
  exact h ((hs y₀ i).trans ((congrArg (ι i) he).trans (map_zero _)))
#print axioms chosenTowerLocalNZ
end Q484.Signed.Direct
