import Q484.MixedSlots.ThreeShiftPoleDenN7

namespace Q484.MixedSlots
open scoped Classical

theorem threeShiftFixedRowN7 {G V W L : Type} [Add G] [DecidableEq G]
    {sample : Finset G} {exc : V → Finset G} {bad : W → Finset G}
    {c : ℕ} {bound : V → G → L → Prop}
    (outside : ∀ v g, g ∉ exc v → ∀ l, bound v g l)
    (hf : ∀ v x, (sample.filter fun y => x+y ∈ exc v).card ≤ c)
    (hc : ∀ w x, (sample.filter fun y => x+y ∈ bad w).card ≤ c)
    (v : V) (w : W) (x : G) {s : Finset G} (hs : s ⊆ sample) :
    ∃ t : Finset G, t ⊆ s ∧ s.card ≤ t.card + 2*c ∧
      ∀ y ∈ t, x+y ∉ exc v ∧ x+y ∉ bad w ∧ ∀ l, bound v (x+y) l := by
  let a := sample.filter fun y => x+y ∈ exc v
  let b := sample.filter fun y => x+y ∈ bad w
  refine ⟨s \ (a ∪ b), Finset.sdiff_subset, ?_, ?_⟩
  · have hu : (a ∪ b).card ≤ c + c :=
      (Finset.card_union_le a b).trans (Nat.add_le_add (hf v x) (hc w x))
    have hi : (s ∩ (a ∪ b)).card ≤ c + c :=
      (Finset.card_le_card Finset.inter_subset_right).trans hu
    have he := Finset.card_sdiff_add_card_inter s (a ∪ b)
    omega
  · intro y hy
    obtain ⟨hy, hout⟩ := Finset.mem_sdiff.mp hy
    have h₁ : x+y ∉ exc v := fun h =>
      hout (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hs hy, h⟩)))
    have h₂ : x+y ∉ bad w := fun h =>
      hout (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hs hy, h⟩)))
    exact ⟨h₁, h₂, outside v _ h₁⟩

#print axioms threeShiftFixedRowN7
end Q484.MixedSlots
