import Mathlib
namespace Q484.MixedSlots
open Finset
open scoped Classical

theorem threeShiftPairSampleN6 {d N p : ℕ} [NeZero N] {B V : Type} [Fintype B] [Nonempty B]
    (scalar : Fin d) (coord : B → Fin 2 → Fin d)
    (hne : ∀ b, coord b 0 ≠ scalar) (hp : 0 < p) (hN : p^2 ≤ N)
    (bad : V → Finset (Fin d → ZMod N))
    (pairs : V → B → ZMod N → Finset (Fin 2 → ZMod N))
    (bound : B → ℕ) (size : ∀ v b a, (pairs v b a).card ≤ bound b)
    (hit : ∀ v z, z ∈ bad v → ∃ b, (fun j => z (coord b j)) ∈ pairs v b (z scalar)) :
    ∃ sample : Finset (Fin d → ZMod N), sample.Nonempty ∧ sample.card = p^2 ∧
      (∀ y ∈ sample, y scalar = 0) ∧
      ∀ v x, (sample.filter fun y => x+y ∈ bad v).card ≤ ∑ b, bound b := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (ZMod N))) (n := p^2) (by simpa [ZMod.card] using hN)
  let diag := fun t : ZMod N => fun j : Fin d => if j = scalar then 0 else t
  have hi : Function.Injective diag := by
    intro a b h
    obtain ⟨i⟩ := ‹Nonempty B›
    simpa [diag,hne i] using congrFun h (coord i 0)
  have hc : (s.image diag).card = p^2 := (card_image_of_injective _ hi).trans hs
  refine ⟨s.image diag, card_pos.mp (by rw [hc]; exact pow_pos hp 2), hc, ?_, ?_⟩
  · intro y hy
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    simp [diag]
  intro v x
  let rows := fun b => (pairs v b (x scalar)).image fun z => diag (z 0 - x (coord b 0))
  refine le_trans (card_le_card (t := univ.biUnion rows) ?_) ?_
  · intro y hy
    obtain ⟨hy,hbad⟩ := mem_filter.mp hy
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb⟩ := hit v _ hbad
    have hscalar : (x + diag t) scalar = x scalar := by simp [diag]
    rw [hscalar] at hb
    refine mem_biUnion.mpr ⟨b,mem_univ _,mem_image.mpr ⟨_,hb,?_⟩⟩
    simp [diag,hne b]
  · exact card_biUnion_le.trans (sum_le_sum fun b _ => card_image_le.trans (size v b _))
#print axioms threeShiftPairSampleN6
end Q484.MixedSlots
