import JKCombined
namespace Q484.Main
theorem shift_room_of_thirds {A B N R D : ℕ}
    (h₁ : (A + B) * 3 < N^2) (h₂ : R * 3 < D) :
    (A + B) * D + R * N^2 < N^2 * D := by
  have hD : 0 < D := Nat.zero_le _ |>.trans_lt h₂
  have hN : 0 < N^2 := Nat.zero_le _ |>.trans_lt h₁
  have h₃ := Nat.mul_lt_mul_of_pos_right h₁ hD
  have h₄ := Nat.mul_lt_mul_of_pos_left h₂ hN
  rw [mul_right_comm (A + B) 3 D] at h₃
  rw [← mul_assoc, mul_comm (N^2) R] at h₄
  omega
end Q484.Main
#print axioms Q484.Main.shift_room_of_thirds
