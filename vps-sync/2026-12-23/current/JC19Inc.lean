import JAB12N9A2
namespace Q484.Main

theorem intersectionGapC19 {n N C D : ℕ} [NeZero N]
    (hinc : D * N^2 ≤ C * N^n) (hsize : 3 * (n+1) * C < N^2) :
    2 * (n+1) * D < N^n := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hsmall : 2 * (n+1) * C < N^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right C (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3))) hsize
  have h : 2 * (n+1) * D * N^2 < N^n * N^2 := by
    calc
      _ = 2 * (n+1) * (D * N^2) := by ring
      _ ≤ 2 * (n+1) * (C * N^n) := Nat.mul_le_mul_left _ hinc
      _ = N^n * (2 * (n+1) * C) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hsmall (pow_pos hN n)
  exact lt_of_not_ge fun hge => (not_lt_of_ge (Nat.mul_le_mul_right _ hge)) h
end Q484.Main
