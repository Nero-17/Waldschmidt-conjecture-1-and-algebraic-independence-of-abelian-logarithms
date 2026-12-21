import JKCombined

namespace Q484.Main
open Finset

abbrev ShiftDistinctPair (draws : ℕ) :=
  {p : Fin draws × Fin draws // p.1 ≠ p.2}

theorem shift_distinct_pair_card (draws : ℕ) :
    Fintype.card (ShiftDistinctPair draws) ≤ draws ^ 2 := by
  have h := Fintype.card_le_of_injective
    (fun p : ShiftDistinctPair draws => p.val) Subtype.val_injective
  simpa [Fintype.card_prod, pow_two] using h

variable {Sample Value Inc Row : Type} [Fintype Sample] [DecidableEq Value]
  {draws : ℕ}

def shiftCollisionEvent (x : Sample → Fin draws → Value)
    (p : ShiftDistinctPair draws) : Finset Sample :=
  univ.filter fun s => x s p.val.1 = x s p.val.2

theorem shift_injective_of_avoid (x : Sample → Fin draws → Value) (s : Sample)
    (avoid : ∀ p, s ∉ shiftCollisionEvent x p) : Function.Injective (x s) := by
  intro i j he
  by_contra h
  exact avoid ⟨(i,j),h⟩ (mem_filter.mpr ⟨mem_univ _,he⟩)

theorem shift_three_bad_distinct [Nonempty Sample] [Fintype Inc] [Fintype Row]
    (x : Sample → Fin draws → Value) (bad : Inc → Finset Sample)
    (rowBad : Row → Finset Sample) (N C D R : ℕ)
    (incidence : (∑ i, (bad i).card) * N^2 ≤ Fintype.card Inc * C * Fintype.card Sample)
    (pair : ∀ p, (shiftCollisionEvent x p).card * N^2 ≤ Fintype.card Sample)
    (rows : (∑ i, (rowBad i).card) * D ≤ R * Fintype.card Sample)
    (room : (Fintype.card Inc * C + draws^2) * D + R * N^2 < N^2 * D) :
    (∑ i, (Sum.elim bad (Sum.elim (shiftCollisionEvent x) rowBad) i).card) <
      Fintype.card Sample := by
  refine shift_three_bad_families bad (shiftCollisionEvent x) rowBad N C D R incidence ?_ rows ?_
  · rw [Finset.sum_mul]
    exact (Finset.sum_le_sum (s := univ) (fun p _ => pair p)).trans_eq (by simp)
  · exact lt_of_le_of_lt (Nat.add_le_add
      (Nat.mul_le_mul_right D (Nat.add_le_add le_rfl (shift_distinct_pair_card draws)))
      le_rfl) room

end Q484.Main
