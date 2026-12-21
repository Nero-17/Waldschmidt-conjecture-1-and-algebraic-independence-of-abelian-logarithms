import JSTorInc

namespace Q484.Local

theorem fw_incidence_dim (g : ℕ) (hg : 0 < g) :
    g + (g+1)*(g-1) + 1 = (g+1)*g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hg)
  rw [Nat.succ_sub_one]
  simp only [Nat.succ_eq_add_one]
  ring

theorem fw_incidence_exponent (g : ℕ) (hg : 0 < g) :
    2 * (g + (g+1)*(g-1)) + 2 = (2*g)*(g+1) := by
  have h := fw_incidence_dim g hg
  rw [show (2*g)*(g+1) = 2*((g+1)*g) by ring, ← h]
  ring

theorem fw_incidence_pow (N g : ℕ) (hg : 0 < g) :
    N ^ (2 * (g + (g+1)*(g-1))) * N^2 = (N^(2*g))^(g+1) := by
  rw [← pow_add, fw_incidence_exponent g hg, pow_mul]

theorem fw_incidence_ratio {N g C m : ℕ} (hg : 0 < g)
    (h : m ≤ C * N ^ (2 * (g + (g+1)*(g-1)))) :
    m * N^2 ≤ C * (N^(2*g))^(g+1) := by
  have bound := Nat.mul_le_mul_right (N^2) h
  rw [Nat.mul_assoc, fw_incidence_pow N g hg] at bound
  exact bound

end Q484.Local
