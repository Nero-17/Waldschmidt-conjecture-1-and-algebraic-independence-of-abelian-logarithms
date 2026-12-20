import Q484.Scales.Paper
namespace Q484.JointCrystal
open Filter Q484.Scales
set_option maxHeartbeats 2200000
theorem curve_power_count {z P N c A d B t : ℕ} (hz : 3 < z)
    (hp : P ≤ z) (hn : N ≤ z^B) (ht : t ≤ N^A) (hc : B*(A+d)+1 ≤ c) :
    3*((t*N^d)*P.choose c) < (z^2)^c := by
  have ht' : t*N^d ≤ z^(B*(A+d)) := by
    rw [pow_mul]
    exact (Nat.mul_le_mul_right _ ht).trans (by rw [← pow_add]; exact Nat.pow_le_pow_left hn _)
  have hl : 3*(t*N^d) < z^c := by
    calc
      3*(t*N^d) ≤ 3*z^(B*(A+d)) := Nat.mul_le_mul_left _ ht'
      _ < z*z^(B*(A+d)) := Nat.mul_lt_mul_of_pos_right hz (by positivity)
      _ ≤ z^c := by rw [mul_comm,← pow_succ]; exact Nat.pow_le_pow_right (by omega) hc
  have hu : P.choose c ≤ z^c := (Nat.choose_le_pow P c).trans (Nat.pow_le_pow_left hp c)
  rw [← mul_assoc,← pow_mul,two_mul,pow_add]
  exact (Nat.mul_le_mul_left _ hu).trans_lt (Nat.mul_lt_mul_of_pos_right hl (by positivity))

theorem curve_power_tests {z N c₀ M : ℕ} {ε : ℝ} (hz : 3 < z)
    (hm : M*3 ≤ z) (hc : 3*(2*c₀) ≤ z) (hzN : z^4 ≤ N)
    (he : (z:ℝ)^4 ≤ (N:ℝ)^ε) :
    3*(2*c₀)*(z^2*M) ≤ N^2 ∧ z^2*M*3 ≤ ⌊(N:ℝ)^ε⌋₊ := by
  have hM : M ≤ z := by omega
  constructor
  · calc
      3*(2*c₀)*(z^2*M) ≤ z*(z^2*z) := Nat.mul_le_mul hc (Nat.mul_le_mul_left _ hM)
      _ = z^4 := by ring
      _ ≤ N := hzN
      _ ≤ N^2 := by nlinarith
  · apply Nat.le_floor
    have h : z^2*M*3 ≤ z^4 := by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ hm).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by decide))
    exact le_trans (by exact_mod_cast h : ((z^2*M*3:ℕ):ℝ) ≤ (z:ℝ)^4) he
#print axioms curve_power_count
#print axioms curve_power_tests
end Q484.JointCrystal
