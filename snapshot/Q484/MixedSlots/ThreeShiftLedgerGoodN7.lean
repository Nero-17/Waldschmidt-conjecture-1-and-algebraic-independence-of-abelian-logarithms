import Q484.MixedSlots.ThreeShiftFixedRowsN7

namespace Q484.MixedSlots

/-- On one retained row, a zero-centred label for every slot detects
nonvanishing of all the original torsion points at the same shift. -/
theorem threeShiftLedgerGoodN7
    {G A I L : Type} [Add G] {X E Y : I → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (E i)] [∀ i, AddCommGroup (Y i)]
    (t₀ : G ≃ A) (T : A → ∀ i, X i)
    (place : ∀ i, X i →+ E i) (j : ∀ i, E i →+ Y i)
    (slot : L → I) (a : ∀ l, E (slot l))
    (cover : ∀ i, ∃ l, slot l = i ∧ a l = 0)
    (x : G) (rows : Finset G)
    (out : ∀ y ∈ rows, ∀ l,
      j (slot l) (place (slot l) (T (t₀ (x + y)) (slot l)) - a l) ≠ 0) :
    ∀ y ∈ rows, ∀ i, T (t₀ (x + y)) i ≠ 0 := by
  intro y hy i
  obtain ⟨l, rfl, ha⟩ := cover i
  intro hz
  apply out y hy l
  rw [hz, map_zero, ha, sub_zero, map_zero]

#print axioms threeShiftLedgerGoodN7
end Q484.MixedSlots
