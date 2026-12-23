import JC19Inc
import JC19Gap

namespace Q484.Main

theorem gridSelection_sizeF19 {n N g s C Cinc : ℕ}
    (hs : 0 < s.choose (g + 1)) (hC : C ≤ Cinc)
    (hsel : 3 * (s.choose (g + 1) * (Fintype.card (Option (Fin n)) * Cinc)) < N^2) :
    3 * (n + 1) * C < N^2 := by
  rw [Fintype.card_option, Fintype.card_fin] at hsel
  refine lt_of_le_of_lt ?_ hsel
  rw [Nat.mul_assoc 3 (n + 1) C]
  apply Nat.mul_le_mul_left
  calc
    (n + 1) * C ≤ (n + 1) * Cinc := Nat.mul_le_mul_left _ hC
    _ = 1 * ((n + 1) * Cinc) := (one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hs

theorem gridSelection_intersectionGapF19 {n N g s C Cinc D : ℕ} [NeZero N]
    (hn : n = 2 * g) (hs : 0 < s.choose (g + 1)) (hC : C ≤ Cinc)
    (hsel : 3 * (s.choose (g + 1) * (Fintype.card (Option (Fin n)) * Cinc)) < N^2)
    (hinc : D * N^2 ≤ C * N^(2 * g)) :
    2 * (n + 1) * D < N^n := by
  rw [← hn] at hinc
  exact intersectionGapC19 hinc (gridSelection_sizeF19 hs hC hsel)

theorem gridSelection_numeratorF19 {n N g s C Cinc D q : ℕ} [NeZero N]
    (hn : n = 2 * g) (hg : 0 < g) (hgs : g + 1 ≤ s) (hC : C ≤ Cinc)
    (hsel : 3 * (s.choose (g + 1) * (Fintype.card (Option (Fin n)) * Cinc)) < N^2)
    (hcard : D ≤ C * N^(2 * (g - 1))) (hq : 1 < q) :
    N^n + (n + 1) * D * q < q * N^n := by
  apply columnJointRows_gapC19 hq
  refine gridSelection_intersectionGapF19 hn (Nat.choose_pos hgs) hC hsel ?_
  refine (Nat.mul_le_mul_right (N^2) hcard).trans ?_
  rw [Nat.mul_assoc, ← pow_add, show 2 * (g - 1) + 2 = 2 * g by omega]

end Q484.Main
