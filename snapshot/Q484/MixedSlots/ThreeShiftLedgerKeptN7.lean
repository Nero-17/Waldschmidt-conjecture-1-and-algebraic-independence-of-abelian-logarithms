import Q484.MixedSlots.ThreeShiftLedgerRestrictN7

namespace Q484.MixedSlots

theorem threeShiftLedgerKeptN7 {G A V W I : Type} [Add G]
    {P : I → Type} [∀ i, AddCommGroup (P i)]
    (t : G ≃ A) (T : ∀ g : G, ∀ i, P i) {N c : ℕ}
    {sample : Finset G} {exc : V → Finset G} {bad : W → Finset G}
    (rows : ∀ v w x (s : Finset G), s ⊆ sample →
      ∃ u : Finset G, u ⊆ s ∧ s.card ≤ u.card + 2*c ∧
        ∀ y ∈ u, x+y ∉ exc v ∧ x+y ∉ bad w ∧
          ∀ i, T (x+y) i ≠ 0 ∧ N • T (x+y) i = 0)
    {s : Finset G} (hs : s ⊆ sample) :
    let good := fun a : A => ∀ i, T (t.symm a) i ≠ 0 ∧ N • T (t.symm a) i = 0
    let keep := fun (v : V) (w : W) (x y : G) => x+y ∉ exc v ∧ x+y ∉ bad w
    ∀ v w x, ∃ u : Finset G, u ⊆ s ∧ s.card ≤ u.card + 2*c ∧
      ∀ y ∈ u, keep v w x y ∧ good (t (x+y)) := by
  intro good keep v w x
  obtain ⟨u,hu,hcard,hrow⟩ := rows v w x s hs
  refine ⟨u,hu,hcard,?_⟩
  intro y hy
  obtain ⟨he,hb,ht⟩ := hrow y hy
  refine ⟨⟨he,hb⟩, ?_⟩
  unfold good
  rw [t.symm_apply_apply]
  exact ht

#print axioms threeShiftLedgerKeptN7
end Q484.MixedSlots
