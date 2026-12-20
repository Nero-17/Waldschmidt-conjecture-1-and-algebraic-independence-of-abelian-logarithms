import JLShiftSplit
import JLShiftRowPower
namespace Q484.Main
open Finset
theorem shift_fixed_subset_bound {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    {draws c : ℕ} (u : Finset (Fin draws)) (hu : u.card = c) (B : Finset Grid) :
    (univ.filter (fun x : Fin draws → Grid => ∀ i ∈ u, x i ∈ B)).card *
      Fintype.card Grid ^ c ≤ B.card ^ c * Fintype.card (Fin draws → Grid) := by
  classical
  let idx : Fin c ≃ ↥u := (Fintype.equivFinOfCardEq (show Fintype.card ↥u = c by simpa using hu)).symm
  let e : Fin c ↪ Fin draws := ⟨fun i => (idx i).val, fun _ _ h => idx.injective (Subtype.ext h)⟩
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
    (shift_row_power_bound (Q484.Local.shiftSplitFixed e Grid) B)
  intro s hs
  exact mem_filter.mpr ⟨mem_univ _, fun i => (mem_filter.mp hs).2 (idx i).val (idx i).property⟩
end Q484.Main
#print axioms Q484.Main.shift_fixed_subset_bound
