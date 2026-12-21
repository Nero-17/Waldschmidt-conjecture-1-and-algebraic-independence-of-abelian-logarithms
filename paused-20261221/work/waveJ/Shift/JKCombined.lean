import U08CommonShift

namespace Q484.Main
open Finset

/-- Count incidence and repeated shifts with denominator N², and the
row failures with an independent denominator. -/
theorem shift_three_bad_families
    {Sample Inc Collision Row : Type} [Fintype Sample] [Nonempty Sample]
    [Fintype Inc] [Fintype Collision] [Fintype Row]
    (bad : Inc → Finset Sample) (repeatBad : Collision → Finset Sample)
    (rowBad : Row → Finset Sample) (N C D R : ℕ)
    (incidence : (∑ i, (bad i).card) * N^2 ≤ Fintype.card Inc * C * Fintype.card Sample)
    (collision : (∑ i, (repeatBad i).card) * N^2 ≤
      Fintype.card Collision * Fintype.card Sample)
    (rows : (∑ i, (rowBad i).card) * D ≤ R * Fintype.card Sample)
    (room : (Fintype.card Inc * C + Fintype.card Collision) * D + R * N^2 < N^2 * D) :
    (∑ i, (Sum.elim bad (Sum.elim repeatBad rowBad) i).card) < Fintype.card Sample := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have large := Nat.mul_lt_mul_of_pos_right room (Fintype.card_pos (α := Sample))
  by_contra! h
  apply (not_le_of_gt large)
  calc
    _ ≤ N^2 * D * ((∑ i, (bad i).card) +
        ((∑ i, (repeatBad i).card) + ∑ i, (rowBad i).card)) :=
      Nat.mul_le_mul_left _ h
    _ = ((∑ i, (bad i).card) * N^2 + (∑ i, (repeatBad i).card) * N^2) * D +
        (∑ i, (rowBad i).card) * D * N^2 := by ring
    _ ≤ _ := (Nat.add_le_add
      (Nat.mul_le_mul_right D (Nat.add_le_add incidence collision))
      (Nat.mul_le_mul_right (N^2) rows)).trans_eq (by ring)

end Q484.Main
#print axioms Q484.Main.shift_three_bad_families
