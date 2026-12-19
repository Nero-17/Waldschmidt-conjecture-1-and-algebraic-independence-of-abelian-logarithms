import Q484.JointCrystal.PairWindowRoundN7

namespace Q484.JointCrystal
open Q484.Scales

theorem pairWindowSlotN7 {m k₁ d L b k : ℕ}
    (e : Fin k ≃ Fin k₁ × Fin ⌈X m ^ 3⌉₊ × Fin d)
    (hd : 0 < d) (hk : 2 ≤ k₁) (hy : 2 ≤ gridY m) (hL : 0 < L)
    (hcut : L ≤ m * ⌈smoothR m⌉₊^b)
    (hscale : ⌈smoothR m⌉₊^(b + 40) ≤ m)
    (hslots : (16 : ℝ) * ((d * k₁ * ⌈X m ^ 3⌉₊ : ℕ) : ℝ) ≤ smoothR m) :
    let R := ⌈gridY m⌉₊
    let side := ⌈(L : ℝ) * smoothR m ^ 40⌉₊
    4 * R^3 * Fintype.card (Fin k₁ × Fin ⌈X m ^ 3⌉₊) ≤ R^8 ∧
    0 < side ∧ side ≤ m^k₁ ∧ 4 * R^3 * (4*k*L) ≤ side := by
  intro R side
  have hh := pairWindowRoundN7 hk hy hL hcut hscale hslots
  have hR : 0 < R := Nat.ceil_pos.mpr (by linarith : 0 < gridY m)
  have hs : 16 * (d * k₁ * ⌈X m ^ 3⌉₊) ≤ R^3 := by
    have hr : smoothR m ≤ (R : ℝ)^3 := hh.2.1.1
    exact_mod_cast hslots.trans hr
  have he := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_fin] at he
  have he' : k = d * k₁ * Fintype.card (Fin ⌈X m ^ 3⌉₊) := by
    rw [he, Fintype.card_fin]
    ring
  constructor
  · have hcard : 4 * Fintype.card (Fin k₁ × Fin ⌈X m ^ 3⌉₊) ≤ R^3 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      rw [Nat.mul_assoc d] at hs
      exact (Nat.mul_le_mul (by decide : 4 ≤ 16) (Nat.le_mul_of_pos_left _ hd)).trans hs
    calc
      _ = R^3 * (4 * Fintype.card (Fin k₁ × Fin ⌈X m ^ 3⌉₊)) := by ring
      _ ≤ R^3 * R^3 := Nat.mul_le_mul_left _ hcard
      _ = R^6 := by rw [← pow_add]
      _ ≤ R^8 := Nat.pow_le_pow_right hR (by decide : 6 ≤ 8)
  · rw [he']
    exact hh.2.2.2

#print axioms pairWindowSlotN7
end Q484.JointCrystal
