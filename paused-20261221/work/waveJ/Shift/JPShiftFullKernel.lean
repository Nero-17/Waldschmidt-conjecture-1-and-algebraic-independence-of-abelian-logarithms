import JMShiftActualCollision
namespace Q484.Main
open Finset
variable {G : Type} [Fintype G]
theorem shift_full_kernel_card (n N g : ℕ)
    (size : Fintype.card G = N ^ (2 * g)) :
    Fintype.card (Fin (n + 1) → G) = N ^ (2 * (g * (n + 1))) := by
  rw [Fintype.card_fun, Fintype.card_fin, size, ← pow_mul, Nat.mul_assoc]
theorem shift_full_kernel_collision_sum [DecidableEq G]
    (draws n N g : ℕ) (hg : 0 < g)
    (size : Fintype.card G = N ^ (2 * g)) :
    (∑ p : ShiftDistinctPair draws,
      (shiftCollisionEvent (fun x : Fin draws → Fin (n + 1) → G => x) p).card) *
      N ^ 2 ≤ draws ^ 2 * Fintype.card (Fin draws → Fin (n + 1) → G) := by
  exact shift_actual_collision_sum draws N (g * (n + 1))
    (Nat.mul_pos hg (Nat.succ_pos n)) (shift_full_kernel_card n N g size)
end Q484.Main
#print axioms Q484.Main.shift_full_kernel_collision_sum
