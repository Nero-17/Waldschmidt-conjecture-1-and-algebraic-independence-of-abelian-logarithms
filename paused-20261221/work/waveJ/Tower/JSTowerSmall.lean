import JQTowerSample
namespace Q484.Mixed

theorem towerSampleSmall {p c bound N m : ℕ} (hn : 0 < N)
    (hc : 2 ≤ c) (ht : c ≤ p^2)
    (budget : (p^2 * p^2) * N^(c-2) + m * ((p^2).choose c * bound^c) < N^(c-1)) :
    (p^2 * p^2) * N^(p^2-1) + (m*N) * ((p^2).choose c * (bound^c * N^(p^2-c))) < N^(p^2) := by
  have h := Nat.mul_lt_mul_of_pos_right budget (pow_pos hn (p^2-c+1))
  rw [Nat.add_mul, Nat.mul_assoc (p^2*p^2), ← pow_add N (c-2) (p^2-c+1), ← pow_add N (c-1) (p^2-c+1),
    show c-2+(p^2-c+1) = p^2-1 by omega,
    show c-1+(p^2-c+1) = p^2 by omega, pow_succ N (p^2-c)] at h
  convert h using 1 <;> ring

theorem towerSampleSmallOfBounds {p c bound N m : ℕ} (hn : 0 < N)
    (hc : 2 ≤ c) (ht : c ≤ p^2)
    (collision : 2 * (p^2 * p^2) < N)
    (bad : 2 * m * (p^2 * bound)^c ≤ N^(c-1)) :
    (p^2 * p^2) * N^(p^2-1) + (m*N) * ((p^2).choose c * (bound^c * N^(p^2-c))) < N^(p^2) := by
  apply towerSampleSmall hn hc ht
  have h₁ := Nat.mul_lt_mul_of_pos_right collision (pow_pos hn (c-2))
  rw [← pow_succ' N (c-2), show c-2+1 = c-1 by omega] at h₁
  rw [mul_pow] at bad
  have h₂ := (Nat.mul_le_mul_left (2*m)
    (Nat.mul_le_mul_right (bound^c) (Nat.choose_le_pow (p^2) c))).trans bad
  rw [Nat.mul_assoc 2] at h₁ h₂
  omega
end Q484.Mixed
