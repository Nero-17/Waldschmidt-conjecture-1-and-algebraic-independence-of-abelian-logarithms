import Mathlib
namespace Q484
theorem seven_highest_layer (J d : ℕ) (hJ : 0 < J) (hd : 0 < d) :
    Nat.choose (J - 1 + d - 1) (d - 1) * J ≤ d * Nat.choose (J + d - 1) d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have he : (j + k + 1) * Nat.choose (j + k) k =
      (k + 1) * Nat.choose (j + k + 1) (k + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos j))
    have h₁ := Nat.choose_mul_factorial_mul_factorial (show k ≤ j + k by omega)
    have h₂ := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ j + k + 1 by omega)
    rw [show j + k - k = j by omega] at h₁
    rw [show j + k + 1 - (k + 1) = j by omega,
      Nat.factorial_succ k, Nat.factorial_succ (j + k)] at h₂
    calc
      _ = (j + k + 1) * (Nat.choose (j + k) k * k.factorial * j.factorial) := by ring
      _ = (j + k + 1) * (j + k).factorial := by rw [h₁]
      _ = _ := by rw [← h₂]; ring
  rw [show j.succ - 1 + k.succ - 1 = j + k by omega,
      show k.succ - 1 = k by omega,
      show j.succ + k.succ - 1 = j + k + 1 by omega]
  change Nat.choose (j + k) k * (j + 1) ≤ (k + 1) * Nat.choose (j + k + 1) (k + 1)
  rw [← he, Nat.mul_comm (Nat.choose (j + k) k)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem seven_highest_layer_with_blocks (J d blocks : ℕ) (hJ : 0 < J) (hd : 0 < d) :
    blocks * Nat.choose (J - 1 + d - 1) (d - 1) * J ≤
      d * (blocks * Nat.choose (J + d - 1) d) := by
  rw [Nat.mul_assoc, Nat.mul_left_comm d blocks]
  exact Nat.mul_le_mul_left blocks (seven_highest_layer J d hJ hd)
end Q484
