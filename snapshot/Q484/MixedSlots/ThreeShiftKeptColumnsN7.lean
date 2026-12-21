import Q484.MixedSlots.ThreeShiftLedgerDiagonalN7

namespace Q484.MixedSlots
open scoped Classical

/-- The two column enumerations agree under inclusion, including their original label. -/
theorem threeShiftKeptColumnsN7 {G β : Type} {sample s kept : Finset G}
    (hs : s ⊆ sample) (hk : kept ⊆ s) (label : ↥sample → β)
    (valid : ↥sample → β → Prop)
    (hvalid : ∀ i : ↥sample, i.val ∈ kept → valid i (label i)) :
    ∃ (col : Fin s.card ↪ ↥sample) (pick : Fin kept.card ↪ Fin s.card),
      (∀ i : ↥sample, i.val ∈ s ↔ ∃ j, col j = i) ∧
      (∀ i : ↥sample, i.val ∈ kept ↔ ∃ j, col (pick j) = i) ∧
      (∀ j, valid (col (pick j)) (label (col (pick j)))) ∧
      ∀ j (i : ↥sample), i.val = (col (pick j)).val → label i = label (col (pick j)) := by
  let a : Fin s.card ≃ ↥s := Fintype.equivOfCardEq (by simp)
  let b : Fin kept.card ≃ ↥kept := Fintype.equivOfCardEq (by simp)
  let col : Fin s.card ↪ ↥sample :=
    ⟨fun j => ⟨(a j).val, hs (a j).property⟩,
      fun _ _ h => a.injective (Subtype.ext (congrArg (fun z : ↥sample => z.val) h))⟩
  let pick : Fin kept.card ↪ Fin s.card :=
    ⟨fun j => a.symm ⟨(b j).val, hk (b j).property⟩,
      fun _ _ h => b.injective (Subtype.ext (congrArg (fun z : ↥s => z.val) (a.symm.injective h)))⟩
  have hval (j : Fin kept.card) : (col (pick j)).val = (b j).val := by
    change (a (a.symm ⟨(b j).val, hk (b j).property⟩)).val = (b j).val
    rw [a.apply_symm_apply]
  refine ⟨col,pick,?_,?_,?_,?_⟩
  · intro i
    constructor
    · intro hi
      obtain ⟨j,hj⟩ := a.surjective ⟨i.val,hi⟩
      exact ⟨j,Subtype.ext (congrArg (fun z : ↥s => z.val) hj)⟩
    · rintro ⟨j,rfl⟩
      exact (a j).property
  · intro i
    constructor
    · intro hi
      obtain ⟨j,hj⟩ := b.surjective ⟨i.val,hi⟩
      exact ⟨j,Subtype.ext ((hval j).trans (congrArg (fun z : ↥kept => z.val) hj))⟩
    · rintro ⟨j,rfl⟩
      rw [hval]
      exact (b j).property
  · intro j
    apply hvalid
    rw [hval]
    exact (b j).property
  · intro j i hi
    exact congrArg label (Subtype.ext hi)

#print axioms threeShiftKeptColumnsN7
end Q484.MixedSlots
