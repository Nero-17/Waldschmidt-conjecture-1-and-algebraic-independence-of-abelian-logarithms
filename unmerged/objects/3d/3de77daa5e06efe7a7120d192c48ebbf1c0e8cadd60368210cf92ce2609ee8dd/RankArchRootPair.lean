import Q484.HeightFull.ChosenGeneratorPoint
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {I B F : Type} [LinearOrder I] [AddCommGroup B] [Field F]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
    (root : ZMod N → F)
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem rankArchRootPair (y : G) (j : PairIndex I) (hr : ∀ a, root a ≠ 0) :
    let x := chosenGeneratorPoint e β coord root y
    let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
    x (.inl ()) = (t.1.val : F) / N ∧
    x (.inr (.inr (j,true))) = root (t.2.2 j) ∧
    x (.inr (.inr (j,false))) = (root (t.2.2 j))⁻¹ ∧
    x (.inr (.inr (j,true))) * x (.inr (.inr (j,false))) = 1 := by
  intro x t
  exact ⟨rfl,rfl,rfl,mul_inv_cancel₀ (hr (t.2.2 j))⟩

#print axioms rankArchRootPair
end
end Q484.HeightGrid
