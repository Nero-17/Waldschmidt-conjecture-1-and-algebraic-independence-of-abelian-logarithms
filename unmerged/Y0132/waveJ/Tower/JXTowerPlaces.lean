import JTTowerRate
namespace Q484.Mixed
theorem towerPlaceCost {s t N R b d : ℕ}
    (hR : 2 ≤ R) (hs : s ≤ R ^ b) (ht : t ≤ R ^ b)
    (hN : N ≤ R ^ d) :
    2 * (s + t) * N ≤ R ^ (b + d + 2) := by
  have h4 : 4 ≤ R ^ 2 := by
    simpa using Nat.pow_le_pow_left hR 2
  calc
    2 * (s + t) * N ≤ 2 * (R ^ b + R ^ b) * R ^ d :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add hs ht)) hN
    _ = R ^ (b + d) * 4 := by rw [pow_add]; ring
    _ ≤ R ^ (b + d) * R ^ 2 := Nat.mul_le_mul_left _ h4
    _ = R ^ (b + d + 2) := (pow_add _ _ _).symm

theorem towerSmallOfCeilPlaces (R : ℝ) (hR : 8 ≤ R)
    {N s t a b d c bound : ℕ}
    (hs : s ≤ ⌈R⌉₊^b) (ht : t ≤ ⌈R⌉₊^b)
    (hN : N ≤ ⌈R⌉₊^d) (hl : ⌈R⌉₊^126 ≤ N)
    (hc : 2 ≤ c) (hct : c ≤ ⌈R^31⌉₊^2)
    (hbudget : ⌈R⌉₊^(a+62) * bound ≤ N) (hk : b+d+2 ≤ a*c) :
    (⌈R^31⌉₊^2 * ⌈R^31⌉₊^2) * N^(⌈R^31⌉₊^2-1) +
      ((s+t)*N) * ((⌈R^31⌉₊^2).choose c * (bound^c * N^(⌈R^31⌉₊^2-c))) <
      N^(⌈R^31⌉₊^2) := by
  have hr : 8 ≤ ⌈R⌉₊ := by exact_mod_cast hR.trans (Nat.le_ceil R)
  have hp : ⌈R ^ 31⌉₊ ≤ ⌈R⌉₊ ^ 31 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact pow_le_pow_left₀ (by linarith : 0 ≤ R) (Nat.le_ceil R) 31
  have hp2 : ⌈R ^ 31⌉₊^2 ≤ ⌈R⌉₊^62 := by
    exact (Nat.pow_le_pow_left hp 2).trans_eq (pow_mul ⌈R⌉₊ 31 2).symm
  have hrpos : 0 < ⌈R⌉₊ := by omega
  have hcol : 2 * (⌈R^31⌉₊^2 * ⌈R^31⌉₊^2) < N := by
    calc
      _ ≤ 2 * (⌈R⌉₊^62 * ⌈R⌉₊^62) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp2 hp2)
      _ < ⌈R⌉₊^2 * (⌈R⌉₊^62 * ⌈R⌉₊^62) :=
        Nat.mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
      _ = ⌈R⌉₊^126 := by ring
      _ ≤ _ := hl
  have hd : ⌈R⌉₊^a * (⌈R^31⌉₊^2 * bound) ≤ N := by
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right bound hp2)).trans
    rw [← mul_assoc, ← pow_add]
    exact hbudget
  exact towerSmallOfDensityRate (by omega) hc hct hcol (by omega : 1 ≤ ⌈R⌉₊)
    (towerPlaceCost (by omega : 2 ≤ ⌈R⌉₊) hs ht hN) hd hk
end Q484.Mixed
