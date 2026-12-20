import Mathlib

namespace Q484.MixedSlots
open scoped Classical
open Finset

theorem threeShiftDiagonalN6 {d N p : ℕ} [NeZero N] (hd : 0 < d)
    (hp : 0 < p) (hN : p^2 ≤ N) :
    ∃ sample : Finset (Fin d → ZMod N), sample.Nonempty ∧ sample.card = p^2 ∧
      ∀ (bad : Finset (Fin d → ZMod N)) (cover : Finset (Fin d × ZMod N)),
        (∀ y ∈ bad, ∃ a ∈ cover, y a.1 = a.2) →
        ∀ x : Fin d → ZMod N, (sample.filter fun y => x+y ∈ bad).card ≤ cover.card := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (ZMod N))) (n := p^2) (by simpa [ZMod.card] using hN)
  let diag := fun t : ZMod N => fun _ : Fin d => t
  have hi : Function.Injective diag := fun _ _ h => congrFun h ⟨0,hd⟩
  have hc : (s.image diag).card = p^2 := (card_image_of_injective _ hi).trans hs
  refine ⟨s.image diag, card_pos.mp (by rw [hc]; exact pow_pos hp 2), hc, ?_⟩
  intro bad cover h x
  refine le_trans (card_le_card (t := cover.image (fun a => diag (a.2 - x a.1))) ?_) card_image_le
  intro y hy
  obtain ⟨hy,hbad⟩ := mem_filter.mp hy
  obtain ⟨t,_,rfl⟩ := mem_image.mp hy
  obtain ⟨a,ha,he⟩ := h _ hbad
  change x a.1 + t = a.2 at he
  exact mem_image.mpr ⟨a,ha,congrArg diag (by rw [← he,add_sub_cancel_left])⟩

#print axioms threeShiftDiagonalN6
end Q484.MixedSlots

