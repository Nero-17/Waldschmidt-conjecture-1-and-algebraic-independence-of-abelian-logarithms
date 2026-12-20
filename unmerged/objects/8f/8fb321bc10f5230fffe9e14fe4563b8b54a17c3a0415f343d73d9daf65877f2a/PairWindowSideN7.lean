import Mathlib

namespace Q484.JointCrystal

/-- The manuscript uses the lower window length L_cut R_s^40.
Here k is the number of slots and k₁ is the exponent in N = m^k₁. -/
theorem pairWindowSideN7 {m k₁ k L R b : ℕ}
    (hk : 2 ≤ k₁) (hR : 0 < R) (hL : 0 < L)
    (hcut : L ≤ m * R^b) (hscale : R^(b + 40) ≤ m)
    (hslots : 16 * k ≤ R^37) :
    let side := L * R^40
    0 < side ∧ side ≤ m^k₁ ∧ 4 * R^3 * (4*k*L) ≤ side := by
  intro side
  have hm : 0 < m := lt_of_lt_of_le (pow_pos hR _) hscale
  refine ⟨Nat.mul_pos hL (pow_pos hR _), ?_, ?_⟩
  · calc
      side ≤ m * R^b * R^40 := Nat.mul_le_mul_right _ hcut
      _ = m * R^(b + 40) := by rw [pow_add, mul_assoc]
      _ ≤ m * m := Nat.mul_le_mul_left m hscale
      _ = m^2 := (pow_two m).symm
      _ ≤ m^k₁ := Nat.pow_le_pow_right hm hk
  · calc
      4 * R^3 * (4*k*L) = L * R^3 * (16*k) := by ring
      _ ≤ L * R^3 * R^37 := Nat.mul_le_mul_left _ hslots
      _ = side := by unfold side; rw [mul_assoc, ← pow_add]

#print axioms pairWindowSideN7
end Q484.JointCrystal
