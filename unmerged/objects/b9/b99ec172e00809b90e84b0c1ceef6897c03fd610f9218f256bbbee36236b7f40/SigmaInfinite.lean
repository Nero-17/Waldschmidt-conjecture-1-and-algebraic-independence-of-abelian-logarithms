import Q484.HeightFull.TowerDivision
namespace Q484.Height
open Q484.Geometry
theorem infinite_of_torsion_count {A : Type} [AddCommGroup A]
    (h : ∀ n : ℕ, n ≠ 0 → Nat.card (killedBy n A) = n ^ 2) : Infinite A := by
  by_contra! hf
  letI : Finite A := hf
  have e := Nat.card_le_card_of_injective
    (fun x : killedBy (Nat.card A + 1) A => x.val) Subtype.val_injective
  rw [h _ (Nat.succ_ne_zero _)] at e
  nlinarith
end Q484.Height
