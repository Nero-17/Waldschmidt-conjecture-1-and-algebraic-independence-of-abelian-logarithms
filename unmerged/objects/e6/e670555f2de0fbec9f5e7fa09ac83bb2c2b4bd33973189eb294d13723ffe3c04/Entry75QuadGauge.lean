import Q484.JointCrystal.Entry75Gauge
namespace Q484.JointCrystal
open Q484.Crystal
variable {k : Type*} [Field k] [CharZero k]
local notation "M₂" => Matrix (Fin 2) (Fin 2)

theorem entry75QuadGauge (X : M₂ k) (t : ℤ) (d : ℕ) (c : k)
    (h : (X - ((t-1 : ℤ) : M₂ k)) * X = X - ((d:ℤ) : M₂ k)) :
    let A := traceGauge (-c) * X * traceGauge c
    A^2 - (t:k) • A + (d:k) • (1:M₂ k) = 0 := by
  have q : X^2 - (t:k) • X + (d:k) • (1:M₂ k) = 0 := by
    rw [Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul, zsmul_eq_mul,
      nsmul_eq_mul, mul_one, sq]
    rw [Int.cast_sub, Int.cast_one, Int.cast_natCast, sub_mul, sub_mul, one_mul] at h
    rw [← sub_eq_zero] at h
    abel_nf at h ⊢
    exact h
  intro A
  have r := congrArg (fun Y => traceGauge (-c) * Y * traceGauge c) q
  dsimp only at r
  rw [mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, add_mul, sub_mul,
    smul_mul_assoc, smul_mul_assoc, trace_gauge_neg_mul, mul_zero, zero_mul] at r
  have sqA : A^2 = traceGauge (-c) * X^2 * traceGauge c := by
    unfold A
    rw [sq, sq, ← mul_assoc, ← mul_assoc, mul_assoc _ (traceGauge c),
      trace_gauge_mul_neg, mul_one, mul_assoc (traceGauge (-c)) X X]
  rw [sqA]
  exact r

#print axioms entry75QuadGauge
end Q484.JointCrystal
