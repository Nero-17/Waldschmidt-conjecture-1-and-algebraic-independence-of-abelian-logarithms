import Mathlib

namespace Q484.MixedSlots

theorem threeShiftBadUnionN6 {G I J V : Type*} [Add G] [DecidableEq G] [Fintype I]
    (sample : Finset G) (bad : I → V → Finset G) (bound : I → ℕ)
    (sparse : ∀ i v x, (sample.filter fun y => x + y ∈ bad i v).card ≤ bound i)
    (slot : J → I) (common : V → Finset G)
    (cover : ∀ v z, z ∈ common v → ∃ j, z ∈ bad (slot j) v)
    (v : V) (x : G) :
    (sample.filter fun y => x + y ∈ common v).card ≤ ∑ i, bound i := by
  let rows := fun i => sample.filter fun y => x + y ∈ bad i v
  refine le_trans (Finset.card_le_card (t := Finset.univ.biUnion rows) ?_) ?_
  · intro y hy
    obtain ⟨hs, hz⟩ := Finset.mem_filter.mp hy
    obtain ⟨j, hj⟩ := cover v _ hz
    exact Finset.mem_biUnion.mpr ⟨slot j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hs, hj⟩⟩
  · exact le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun i _ => sparse i v x)

#print axioms threeShiftBadUnionN6
end Q484.MixedSlots

