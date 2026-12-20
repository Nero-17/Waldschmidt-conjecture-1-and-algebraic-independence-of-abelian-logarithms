import Q484.SingleCrystal.PairGuardMaskN6

namespace Q484.HeightGrid

/-- The block index includes the fixed label. The place threshold is independent
of both the label and the block. Count rows exceeding any of the tests. -/
theorem pairMaskBlocksN6 {X B V J Label : Type} [Fintype X] [DecidableEq X]
    [Fintype B] (Y : Type) [Fintype Y] [DecidableEq Y]
    (label : X → Label) (j₀ : B → Label)
    (rows : B → Finset X) (miss : Finset X)
    (fixed : ∀ b x, x ∈ rows b → label x = j₀ b)
    (partition : ∀ i b, i ≠ b → j₀ i = j₀ b → Disjoint (rows i) (rows b))
    (covers : ∀ x, x ∈ miss ∨ ∃ b, x ∈ rows b)
    (threshold : V → ℝ) (proximity : V → J → X → WithTop ℝ)
    (count : ℕ) {R : ℝ} (hR : 0 < R)
    (hm : 2 * (miss.card:ℝ) * R^31 ≤ Fintype.card X)
    (hlength : ∀ b, 2 * (count:ℝ) * R^31 ≤ (rows b).card)
    (sparse : ∀ v b, ∃ exceptions : Finset X, exceptions.card ≤ count ∧
      ∀ x ∈ rows b, ∀ j, (threshold v : WithTop ℝ) < proximity v j x → x ∈ exceptions) :
    ∃ mask : V → Finset X, (∀ v j x, (threshold v : WithTop ℝ) < proximity v j x →
      x ∈ mask v) ∧ ∃ deleted : ℕ,
        (∀ v, (Finset.univ (α := Y) ×ˢ mask v).card ≤ deleted) ∧
        (deleted:ℝ)*R^31 ≤ Fintype.card (Y × X) := by
  classical
  choose bad size hits using sparse
  have disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset B)) rows := by
    intro i _ b _ ne
    by_cases h : j₀ i = j₀ b
    · exact partition i b ne h
    · exact Finset.disjoint_left.mpr fun _ hx hy =>
        h ((fixed i _ hx).symm.trans (fixed b _ hy))
  have total : ∑ b, (rows b).card ≤ Fintype.card X := by
    rw [← Finset.card_biUnion disj]
    exact Finset.card_le_univ _
  refine pairGuardMaskN6 Y rows bad miss
    (fun v j x => (threshold v : WithTop ℝ) < proximity v j x) ?_ total hR hm ?_
  · intro v j x hx
    rcases covers x with h | ⟨b,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨b,hits v b x h j hx⟩
  · intro v b
    refine le_trans ?_ (hlength b)
    gcongr
    exact size v b

#print axioms pairMaskBlocksN6
end Q484.HeightGrid

