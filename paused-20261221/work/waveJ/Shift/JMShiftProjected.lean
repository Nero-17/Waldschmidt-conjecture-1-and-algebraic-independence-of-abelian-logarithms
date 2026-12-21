import JMTorSplit
import JLShiftRowPower
import JLShiftHeavy

namespace Q484.Main
open Finset Q484.Local

/-- The random draws live in the full translation kernel. A given row test
only sees their projections to its own factor. -/
theorem projected_shift_heavy_bound
    {H G : Type} [Group H] [Group G] [Fintype H] [Fintype G]
    [DecidableEq H] [DecidableEq G] (f : H →* G) (hf : Function.Surjective f)
    (L c : ℕ) (B : Finset G) :
    (univ.filter (fun x : Fin L → H =>
      c ≤ (univ.filter (fun i => f (x i) ∈ B)).card)).card * Fintype.card G ^ c ≤
      L.choose c * B.card ^ c * Fintype.card (Fin L → H) := by
  classical
  let fail := fun x : Fin L → H => univ.filter (fun i => f (x i) ∈ B)
  rw [← Finset.card_univ (α := Fin L → H)]
  apply shift_heavy_card univ fail c (Fintype.card G ^ c) (B.card ^ c)
  intro s hs
  let sel : Fin c ≃ ↥s := (Fintype.equivFinOfCardEq
    (show Fintype.card ↥s = c by simpa using hs)).symm
  let e : Fin c ↪ Fin L := sel.toEmbedding.trans (Function.Embedding.subtype _)
  let split := fwSampleSplit e f hf
  letI : Fintype f.ker := Fintype.ofFinite _
  have bound := shift_row_power_bound split B
  rw [Finset.card_univ]
  refine (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)).trans bound
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
  have hi : e i ∈ s := (sel i).property
  rw [show (split x).1 i = f (x (e i)) from fwSampleSplit_fst e f hf x i]
  exact (mem_filter.mp ((mem_filter.mp hx).2 hi)).2

end Q484.Main
#print axioms Q484.Main.projected_shift_heavy_bound
