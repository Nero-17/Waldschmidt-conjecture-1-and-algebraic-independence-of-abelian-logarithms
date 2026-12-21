import Mathlib

namespace Q484.JointCrystal

variable {K : Type*} [NormedField K]

-- Coefficients of 1 - q² X after removing the first two zero terms.
theorem cmPole_divisible (a : ℕ → K) (h0 : a 0 = 1)
    (heven : ∀ n : ℕ, a (2*n+1) = 0) (n : ℕ) :
    (if n = 0 then (1 : K) else 0) - a n =
      if n < 2 then 0 else -a (n - 2 + 2) := by
  have h1 : a 1 = 0 := by simpa using heven 0
  match n with
  | 0 => simp [h0]
  | 1 => simp [h1]
  | n+2 => simp

theorem cmPole_regular (a : ℕ → K) (h0 : a 0 = 1)
    (heven : ∀ n : ℕ, a (2*n+1) = 0) (q x : K) (hq : q ≠ 0)
    (h : HasSum (fun n : ℕ => a n * q ^ n) (q ^ 2 * x)) :
    HasSum (fun n : ℕ => -a (n+2) * q ^ n) (-x + (q ^ 2)⁻¹) := by
  have h1 : a 1 = 0 := by simpa using heven 0
  have ht : HasSum (fun n : ℕ => a (n+2) * q ^ (n+2)) (q ^ 2 * x - 1) := by
    have hs := (hasSum_nat_add_iff' 2).mpr h
    simpa [Finset.sum_range_succ, h0, h1] using hs
  have hu := ht.mul_right (-(q ^ 2)⁻¹)
  have hv : (q ^ 2 * x - 1) * (-(q ^ 2)⁻¹) = -x + (q ^ 2)⁻¹ := by
    field_simp
    <;> ring
  rw [hv] at hu
  convert hu using 1
  funext n
  rw [pow_add]
  field_simp
  <;> ring

end Q484.JointCrystal
