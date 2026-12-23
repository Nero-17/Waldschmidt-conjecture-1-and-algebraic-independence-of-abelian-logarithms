import JAB12N5B3
namespace Q484.Tensor

theorem precisionExponentC19 (R P C lossExponent T loss : ℕ)
    (hR : 3 ≤ R) (hP : 0 < P)
    (hT : max C lossExponent + 1 ≤ T) (hloss : loss ≤ P * R^lossExponent)
    (direction localization : ℝ)
    (hd : direction ≤ 1 / (2:ℝ)^(P*R^T))
    (hl : localization ≤ 1 / (2:ℝ)^(P*R^T)) :
    direction + localization ≤ 1 / (2:ℝ)^(loss + P*R^C) := by
  refine precisionPairAB direction localization (P*R^T) loss (P*R^C) ?_ hd hl
  have hm : 0 < P * R^(max C lossExponent) := Nat.mul_pos hP (pow_pos (by omega) _)
  have hc := Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by omega : 0 < R) (le_max_left C lossExponent))
  have he := Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by omega : 0 < R) (le_max_right C lossExponent))
  have ht := Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by omega : 0 < R) hT)
  rw [pow_succ,← Nat.mul_assoc] at ht
  have hh := Nat.mul_le_mul_left (P * R^(max C lossExponent)) hR
  omega
end Q484.Tensor
