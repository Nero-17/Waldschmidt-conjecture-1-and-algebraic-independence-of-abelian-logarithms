import JPShiftFullKernel

namespace Q484.Main

theorem shift_row_collision_sum {Row G : Type} [Fintype Row] [DecidableEq Row] [Fintype G]
    (draws n N g : ℕ) (hg : 0 < g) (row : Row ≃ (Fin (n + 1) → G))
    (size : Fintype.card G = N ^ (2 * g)) :
    (∑ p : ShiftDistinctPair draws,
      (shiftCollisionEvent (fun x : Fin draws → Row => x) p).card) * N ^ 2 ≤
      draws ^ 2 * Fintype.card (Fin draws → Row) := by
  exact shift_actual_collision_sum draws N (g * (n + 1))
    (Nat.mul_pos hg (Nat.succ_pos n))
    ((Fintype.card_congr row).trans (shift_full_kernel_card n N g size))

end Q484.Main
#print axioms Q484.Main.shift_row_collision_sum