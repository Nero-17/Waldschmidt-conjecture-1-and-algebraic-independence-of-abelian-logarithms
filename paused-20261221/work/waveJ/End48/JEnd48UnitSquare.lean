import Mathlib

namespace Q484.End48

variable {R : Type*} [CommRing R]

/-- The product of two errors divisible by two vanishes in characteristic dividing four. -/
theorem even_errors_mul_eq_zero (h4 : (4 : R) = 0) {a b : R}
    (ha : 2 ∣ a) (hb : 2 ∣ b) : a * b = 0 := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  calc
    2 * u * (2 * v) = 4 * (u * v) := by ring
    _ = 0 := by rw [h4, zero_mul]

theorem square_pow31_eq_one (h4 : (4 : R) = 0) {y : R}
    (hy : 2 ∣ y ^ 31 - 1) : (y ^ 2) ^ 31 = 1 := by
  obtain ⟨u, hu⟩ := hy
  have hy' : y ^ 31 = 1 + 2 * u := by
    rw [← hu]
    ring
  calc
    (y ^ 2) ^ 31 = (y ^ 31) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 31]
    _ = 1 + 4 * (u + u ^ 2) := by rw [hy']; ring
    _ = 1 := by rw [h4, zero_mul, add_zero]

/-- The correction is recorded in the ideal (2), without choosing halves. -/
theorem unit_pow31_error_mul (h4 : (4 : R) = 0) (x y : Rˣ)
    (hx : 2 ∣ (x : R) ^ 31 - 1) (hy : 2 ∣ (y : R) ^ 31 - 1) :
    ((↑(x * y) : R) ^ 31 - 1) =
      ((x : R) ^ 31 - 1) + ((y : R) ^ 31 - 1) := by
  rw [Units.val_mul, mul_pow]
  have h := even_errors_mul_eq_zero h4 hx hy
  calc
    (x : R) ^ 31 * (y : R) ^ 31 - 1 =
        ((x : R) ^ 31 - 1) + ((y : R) ^ 31 - 1) +
          ((x : R) ^ 31 - 1) * ((y : R) ^ 31 - 1) := by ring
    _ = _ := by rw [h, add_zero]

end Q484.End48
