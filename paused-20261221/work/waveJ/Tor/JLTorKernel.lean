import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card

namespace Q484.Local

theorem fw_preimage_ncard_of_surjective {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (f : G →* H) (hf : Function.Surjective f) (B : Set H) :
    (f ⁻¹' B).ncard = B.ncard * Nat.card f.ker := by
  classical
  choose lift hlift using hf
  let e : (f ⁻¹' B) ≃ B × f.ker :=
    { toFun := fun x =>
        (⟨f x.val, x.property⟩, ⟨(lift (f x.val))⁻¹ * x.val, by
          change f ((lift (f x.val))⁻¹ * x.val) = 1
          rw [map_mul, map_inv, hlift, inv_mul_cancel]⟩)
      invFun := fun y => ⟨lift y.1.val * y.2.val, by
        change f (lift y.1.val * y.2.val) ∈ B
        have h : f y.2.val = 1 := y.2.property
        rw [map_mul, hlift, h, mul_one]
        exact y.1.property⟩
      left_inv := by
        intro x
        apply Subtype.ext
        exact mul_inv_cancel_left _ _
      right_inv := by
        intro y
        have h : f (lift y.1.val * y.2.val) = y.1.val := by
          have hk : f y.2.val = 1 := y.2.property
          rw [map_mul, hlift, hk, mul_one]
        apply Prod.ext
        · exact Subtype.ext h
        · apply Subtype.ext
          change (lift (f (lift y.1.val * y.2.val)))⁻¹ * (lift y.1.val * y.2.val) = y.2.val
          rw [h, inv_mul_cancel_left] }
  change Nat.card (f ⁻¹' B) = Nat.card B * Nat.card f.ker
  rw [Nat.card_congr e, Nat.card_prod]

end Q484.Local
