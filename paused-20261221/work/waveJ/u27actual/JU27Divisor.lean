import JU27Exceptional

namespace Q484.U27Actual

theorem card_divisors_pow_two {H k : ℕ} (h : H + 1 = 2 ^ k) :
    (H + 1).divisors.card = k + 1 := by
  have heq : (H + 1).divisors =
      (Finset.range (k + 1)).image (fun j : ℕ => 2 ^ j) := by
    ext d
    constructor
    · intro hd
      have hdvd := (Nat.mem_divisors.mp hd).1
      rw [h] at hdvd
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
    · intro hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      refine Nat.mem_divisors.mpr ⟨?_, Nat.succ_ne_zero H⟩
      rw [h]
      exact pow_dvd_pow 2 (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [heq, Finset.card_image_of_injective _
    (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective, Finset.card_range]

theorem card_exceptional_pow_two {H k : ℕ} (B : ℕ) (h : H + 1 = 2 ^ k) :
    (exceptional H B).card ≤ (k + 1) * (2 * B + 1) := by
  simpa only [card_divisors_pow_two h] using card_exceptional H B

theorem card_outside_exceptional_pow_two {H k : ℕ} (B : ℕ) (h : H + 1 = 2 ^ k)
    (s : Finset ℤ) :
    s.card - (k + 1) * (2 * B + 1) ≤ (s \ exceptional H B).card := by
  have hcard := Finset.card_sdiff_add_card_inter s (exceptional H B)
  have hle : (s ∩ exceptional H B).card ≤ (k + 1) * (2 * B + 1) :=
    (Finset.card_le_card Finset.inter_subset_right).trans (card_exceptional_pow_two B h)
  omega

end Q484.U27Actual
