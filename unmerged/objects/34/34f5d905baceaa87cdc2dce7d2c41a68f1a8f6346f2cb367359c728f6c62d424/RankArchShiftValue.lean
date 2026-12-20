import Q484.HeightFull.RankArchShift
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height
noncomputable section
variable {I : Type} [LinearOrder I] {d N : ℕ}
    (e : Fin d ≃ Col I (PairIndex I))
    (r : I → ZMod N × ZMod N) (c : PairIndex I → ZMod N)
    (f : ZMod N → (I → ZMod N × ZMod N) → PureCopies (ZMod N) → PairIndex I → ZMod N)
local notation "G" => Multiplicative (Fin d → ZMod N)
open scoped Classical
variable [NeZero N] {B F K : Type} [AddCommGroup B] [Field F] [Field K]
    (β : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
    (root : ZMod N → F) (σ : F →+* K)
theorem rankArchShiftValue (y : G) :
    let t := columnSplit I N (y.toAdd ∘ e.symm)
    let x := chosenGeneratorPoint e β coord root (rankArchShift e r c f y)
    σ (x (.inl ())) = (t.1.1.val : K) / N ∧
    (∀ i k, σ (x (.inr (.inl (.inl i,k)))) =
      σ (coord (β.symm ((t.1.2.1+t.1.1 • r) i)).val k)) ∧
    (∀ j, σ (x (.inr (.inr (j,true)))) =
      σ (root ((t.1.2.2+f t.1.1 t.1.2.1 t.2+t.1.1 • c) j))) := by
  simp only [chosenGeneratorPoint,chosenGeneratorBase,Sum.elim_inl,
    rankArchShift_split,map_div₀,map_natCast,if_true,true_and,forall_const]
  exact ⟨fun _ => trivial, fun _ => trivial⟩

#print axioms rankArchShiftValue
end
end Q484.HeightGrid

