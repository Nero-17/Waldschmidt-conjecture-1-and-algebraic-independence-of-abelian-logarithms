import Mathlib

namespace Q484.Shift

theorem u5FullLabelCard (N d k L₁ m : ℕ) (hN : 0 < N)
    (S₀ : AddSubgroup (Fin (d ^ k) → ZMod N)) (hm : S₀.index = m) :
    m * Nat.card S₀ = N ^ (d ^ k) ∧
    Nat.card ((Fin k → Fin L₁) → (↥S₀ × Fin m)) = N ^ (d ^ k * L₁ ^ k) := by
  letI : NeZero N := ⟨hN.ne'⟩
  have hZ : Nat.card (ZMod N) = N := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have labels : m * Nat.card S₀ = N ^ (d ^ k) := by
    rw [← hm, S₀.index_mul_card, Nat.card_fun, hZ, Nat.card_fin]
  refine ⟨labels, ?_⟩
  rw [Nat.card_fun, Nat.card_prod, Nat.card_fin, Nat.card_fun, Nat.card_fin,
    Nat.card_fin, mul_comm (Nat.card S₀) m, labels, pow_mul]

#print axioms u5FullLabelCard
end Q484.Shift
