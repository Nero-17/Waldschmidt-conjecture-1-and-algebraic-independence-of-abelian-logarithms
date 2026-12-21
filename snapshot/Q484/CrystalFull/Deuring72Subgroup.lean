import Mathlib

namespace Q484.Crystal
open Filter

theorem deuring72_subgroup {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Infinite G]
    (f : G →+ H) (hf : Function.Injective f) (b : AddMonoid.End H)
    (h : ∀ᶠ x in cofinite, ∃ y, f y = b (f x)) :
    ∃ β : AddMonoid.End G, ∀ x, f (β x) = b (f x) := by
  have all : ∀ x, ∃ y, f y = b (f x) := by
    intro x
    have shift : ∀ᶠ z in cofinite, ∃ y, f y = b (f (x + z)) := by
      apply eventually_cofinite.mpr
      exact (eventually_cofinite.mp h).preimage
        (show Function.Injective (fun z : G => x + z) from fun _ _ eq => add_left_cancel eq).injOn
    obtain ⟨z,⟨u,hu⟩,⟨v,hv⟩⟩ := (shift.and h).exists
    exact ⟨u - v, by rw [map_sub,hu,hv,map_add,map_add,add_sub_cancel_right]⟩
  choose g hg using all
  refine ⟨{ toFun := g, map_zero' := ?_, map_add' := ?_ },hg⟩
  · apply hf
    rw [hg,map_zero,map_zero]
  · intro x y
    apply hf
    rw [hg,map_add f (g x),hg,hg,map_add,map_add]

end Q484.Crystal
