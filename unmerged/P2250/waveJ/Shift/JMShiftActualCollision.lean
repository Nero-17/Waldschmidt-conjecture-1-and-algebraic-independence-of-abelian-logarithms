import JLShiftSplit
import JLShiftCollision
import JLShiftInjective

namespace Q484.Main
open Finset

variable {draws : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]

def shiftPairEmbedding (p : ShiftDistinctPair draws) : Fin 2 ↪ Fin draws where
  toFun i := if i = 0 then p.val.1 else p.val.2
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [p.property, Ne.symm p.property]

theorem shift_actual_pair_bound (N g : ℕ) (hg : 0 < g)
    (size : Fintype.card Grid = N ^ (2 * g)) (p : ShiftDistinctPair draws) :
    (shiftCollisionEvent (fun x : Fin draws → Grid => x) p).card * N ^ 2 ≤
      Fintype.card (Fin draws → Grid) := by
  exact shift_pair_collision_square
    (Q484.Local.shiftSplitFixed (shiftPairEmbedding p) Grid) N g hg size

theorem shift_actual_collision_sum (draws N g : ℕ) (hg : 0 < g)
    (size : Fintype.card Grid = N ^ (2 * g)) :
    (∑ p : ShiftDistinctPair draws,
      (shiftCollisionEvent (fun x : Fin draws → Grid => x) p).card) * N ^ 2 ≤
      draws ^ 2 * Fintype.card (Fin draws → Grid) := by
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _p : ShiftDistinctPair draws, Fintype.card (Fin draws → Grid) :=
      sum_le_sum (fun p _ => shift_actual_pair_bound N g hg size p)
    _ = Fintype.card (ShiftDistinctPair draws) * Fintype.card (Fin draws → Grid) := by
      simp
    _ ≤ _ := Nat.mul_le_mul_right _ (shift_distinct_pair_card draws)

end Q484.Main
#print axioms Q484.Main.shift_actual_pair_bound
#print axioms Q484.Main.shift_actual_collision_sum
