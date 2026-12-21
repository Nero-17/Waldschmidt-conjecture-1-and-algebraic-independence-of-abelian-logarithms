import Q484.MixedSlots.ThreeShiftFixedRowN7

namespace Q484.MixedSlots
open scoped Classical

theorem threeShiftFixedPickN7 {G V W L : Type} [Add G] [DecidableEq G]
    {sample : Finset G} {exc : V → Finset G} {bad : W → Finset G}
    {c : ℕ} {bound : V → G → L → Prop}
    (outside : ∀ v g, g ∉ exc v → ∀ l, bound v g l)
    (hf : ∀ v x, (sample.filter fun y => x+y ∈ exc v).card ≤ c)
    (hc : ∀ w x, (sample.filter fun y => x+y ∈ bad w).card ≤ c)
    (v : V) (w : W) (x : G) {s : Finset G} (hs : s ⊆ sample)
    (hl : 2*c < s.card) :
    ∃ y ∈ s, x+y ∉ exc v ∧ x+y ∉ bad w ∧ ∀ l, bound v (x+y) l := by
  obtain ⟨t, ht, hcard, hgood⟩ := threeShiftFixedRowN7 outside hf hc v w x hs
  have hpos : 0 < t.card := by omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  exact ⟨y, ht hy, hgood y hy⟩

theorem threeShiftFixedSelectN7 {G V W L I : Type} [Add G] [DecidableEq G]
    {sample : Finset G} {exc : V → Finset G} {bad : W → Finset G}
    {c : ℕ} {bound : V → G → L → Prop}
    (outside : ∀ v g, g ∉ exc v → ∀ l, bound v g l)
    (hf : ∀ v x, (sample.filter fun y => x+y ∈ exc v).card ≤ c)
    (hc : ∀ w x, (sample.filter fun y => x+y ∈ bad w).card ≤ c)
    (v : V) (w : W) (x : I → G) {s : I → Finset G}
    (hs : ∀ i, s i ⊆ sample) (hl : ∀ i, 2*c < (s i).card) :
    ∃ y : I → G, ∀ i, y i ∈ s i ∧ x i+y i ∉ exc v ∧ x i+y i ∉ bad w ∧
      ∀ l, bound v (x i+y i) l := by
  exact Classical.axiomOfChoice (fun i =>
    threeShiftFixedPickN7 outside hf hc v w (x i) (hs i) (hl i))

#print axioms threeShiftFixedPickN7
#print axioms threeShiftFixedSelectN7
end Q484.MixedSlots
