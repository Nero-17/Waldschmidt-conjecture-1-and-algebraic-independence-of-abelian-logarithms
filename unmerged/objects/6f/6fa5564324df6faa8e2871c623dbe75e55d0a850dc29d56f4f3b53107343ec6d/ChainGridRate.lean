import Q484.Readout.GridTube
namespace Q484.Readout
theorem chainGridRate {R : ℝ} {a b : ℕ} (hr : 2 ≤ R) (hb : a * ⌊R⌋₊ ^ 41 ≤ 2*b) :
    a * ⌊R⌋₊ ^ 40 ≤ b := by
  have h : 2 ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast hr)
  rw [pow_succ,← mul_assoc] at hb
  have h' := (Nat.mul_le_mul_left (a * ⌊R⌋₊ ^ 40) h).trans hb
  omega
#print axioms chainGridRate
end Q484.Readout
