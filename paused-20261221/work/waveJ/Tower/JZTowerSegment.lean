import JQTowerLength

namespace Q484.HeightGrid

theorem towerBlockLastEnd {N size : ℕ} (j : Fin (N / size))
    (hlast : j.val + 1 = N / size) :
    j.val * size + towerBlockLength N size j = N := by
  rw [towerBlockLength, if_pos hlast, ← Nat.add_assoc, ← Nat.succ_mul,
    Nat.succ_eq_add_one, hlast, Nat.mul_comm (N / size) size]
  exact Nat.div_add_mod N size

theorem towerBlockEnd_le {N size : ℕ} (j : Fin (N / size)) :
    j.val * size + towerBlockLength N size j ≤ N := by
  by_cases h : j.val + 1 = N / size
  · exact (towerBlockLastEnd j h).le
  rw [towerBlockLength, if_neg h, Nat.add_zero, ← Nat.succ_mul]
  exact le_trans (Nat.mul_le_mul_right size (show j.val + 1 ≤ N / size from j.isLt))
    (Nat.div_mul_le_self N size)

theorem towerBlockLength_le_total {N size : ℕ} (j : Fin (N / size)) :
    towerBlockLength N size j ≤ N := by
  have := towerBlockEnd_le j
  omega

theorem towerBlockOnlyLength {N size : ℕ} (j : Fin (N / size))
    (hone : N / size = 1) : towerBlockLength N size j = N := by
  have hj : j.val = 0 := by omega
  simpa only [hj, Nat.zero_mul, Nat.zero_add] using
    towerBlockLastEnd j (by omega)

def towerBlockEmbedding {N size : ℕ} (j : Fin (N / size)) :
    Fin (towerBlockLength N size j) ↪ Fin N where
  toFun a := towerBlockIndex N size ⟨j, a⟩
  inj' := by
    intro a b h
    have he : j.val * size + a.val = j.val * size + b.val := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel he)

theorem towerGridSegmentBudget (r : ℝ) (hr : 8 ≤ r) (N : ℕ)
    (enough : ⌈r^60⌉₊ ≤ N) (j : Fin (N / ⌈r^60⌉₊)) :
    r^31 ≤ 2 * (towerBlockLength N ⌈r^60⌉₊ j : ℝ) ∧
    towerBlockLength N ⌈r^60⌉₊ j ≤ 2 * ⌈r^60⌉₊ ∧
    towerBlockLength N ⌈r^60⌉₊ j ≤ N ∧
    j.val * ⌈r^60⌉₊ + towerBlockLength N ⌈r^60⌉₊ j ≤ N ∧
    Nonempty (Fin (towerBlockLength N ⌈r^60⌉₊ j) ↪ Fin N) := by
  obtain ⟨hl, hu⟩ := towerGridLengthBudget r hr N enough j
  exact ⟨hl, hu, towerBlockLength_le_total j, towerBlockEnd_le j,
    ⟨towerBlockEmbedding j⟩⟩

end Q484.HeightGrid
