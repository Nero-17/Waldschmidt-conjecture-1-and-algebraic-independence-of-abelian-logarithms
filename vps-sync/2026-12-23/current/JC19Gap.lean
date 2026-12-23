import JAB12N9B2
namespace Q484.Main

theorem columnJointRows_gapC19 {n N D q : ℕ} (hq : 1 < q)
    (h : 2 * (n + 1) * D < N ^ n) :
    N ^ n + (n + 1) * D * q < q * N ^ n := by
  have hmul := Nat.mul_lt_mul_of_pos_right h (show 0 < q by omega)
  have hbase := Nat.mul_le_mul_right (N ^ n) (show 2 ≤ q by omega)
  nlinarith

theorem columnJointRows_positiveC19 {n N q D missed : ℕ} [NeZero N]
    (hbudget : missed * q * N ^ n ≤ Fintype.card (Option (Fin n) → Fin n → ZMod N) *
        (N ^ n + (n + 1) * D * q))
    (hq : 1 < q) (h : 2 * (n + 1) * D < N ^ n) :
    missed < Fintype.card (Option (Fin n) → Fin n → ZMod N) :=
  columnJointRows_strictAB hbudget (columnJointRows_gapC19 hq h)
end Q484.Main
