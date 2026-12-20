import JKCombined

namespace Q484.Main
open Finset

/-- A single ordered block avoids all incidence, collision and heavy-row
events. The two risk bounds may use different denominators. -/
theorem choose_common_shift_block
    {Sample Inc Collision Row : Type} [Fintype Sample] [Nonempty Sample]
    [Fintype Inc] [Fintype Collision] [Fintype Row]
    (bad : Inc → Finset Sample) (repeatBad : Collision → Finset Sample)
    (rowBad : Row → Finset Sample) (N C D R : ℕ)
    (incidence : (∑ i, (bad i).card) * N^2 ≤ Fintype.card Inc * C * Fintype.card Sample)
    (collision : (∑ i, (repeatBad i).card) * N^2 ≤
      Fintype.card Collision * Fintype.card Sample)
    (rows : ∀ i, (rowBad i).card * D ≤ R * Fintype.card Sample)
    (sparse : (Fintype.card Inc * C + Fintype.card Collision) * 3 < N^2)
    (decay : Fintype.card Row * R * 3 < D) :
    ∃ x, (∀ i, x ∉ bad i) ∧ (∀ j, x ∉ repeatBad j) ∧ (∀ k, x ∉ rowBad k) := by
  classical
  have allRows : (∑ i, (rowBad i).card) * D ≤
      Fintype.card Row * R * Fintype.card Sample := by
    rw [Finset.sum_mul, Nat.mul_assoc]
    exact (Finset.sum_le_sum (s := univ) (fun i _ => rows i)).trans_eq (by simp)
  have room : (Fintype.card Inc * C + Fintype.card Collision) * D +
      Fintype.card Row * R * N^2 < N^2 * D := by
    have dpos : 0 < D := Nat.zero_le _ |>.trans_lt decay
    have h₁ := Nat.mul_lt_mul_of_pos_right sparse dpos
    have h₂ := Nat.mul_le_mul_right (N^2) decay.le
    nlinarith only [h₁, h₂, Nat.zero_le (N^2 * D)]
  have small := shift_three_bad_families bad repeatBad rowBad N C D
    (Fintype.card Row * R) incidence collision allRows room
  let events := Sum.elim bad (Sum.elim repeatBad rowBad)
  have hlt : (univ.biUnion events).card < (univ : Finset Sample).card := by
    rw [card_univ]
    exact lt_of_le_of_lt card_biUnion_le small
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card hlt
  have avoid : ∀ i, x ∉ events i := fun i hi => hx (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
  exact ⟨x, fun i => avoid (.inl i), fun j => avoid (.inr (.inl j)),
    fun k => avoid (.inr (.inr k))⟩

end Q484.Main
#print axioms Q484.Main.choose_common_shift_block
