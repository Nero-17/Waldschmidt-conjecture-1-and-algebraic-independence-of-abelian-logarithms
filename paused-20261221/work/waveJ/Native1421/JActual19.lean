import Mathlib
namespace Q484.Native1421
theorem markedBatchCommonMultiple (batch : ℕ → Prop)
    (run : ∀ k : ℕ, 0 < k → ∃ m : ℕ, 0 < m ∧ k ∣ m ∧ batch m)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ∃ m : ℕ, N < m ∧ a ∣ m ∧ b ∣ m ∧ batch m := by
  obtain ⟨m, hm, hd, hmB⟩ := run (a * b * (N + 1)) (by positivity)
  have hmul : a * b ∣ m := dvd_trans (dvd_mul_right _ _) hd
  have hN : N + 1 ∣ m := dvd_trans (dvd_mul_left _ _) hd
  exact ⟨m, Nat.le_of_dvd hm hN, dvd_trans (dvd_mul_right _ _) hmul,
    dvd_trans (dvd_mul_left _ _) hmul, hmB⟩
end Q484.Native1421
