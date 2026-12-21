import JKCombined

namespace Q484.Main
open Finset

theorem shift_uniform_rows
    {Sample Row G : Type} [Fintype Sample] [Fintype Row]
    (rowBad : Row → Finset Sample) (B : Row → Finset G)
    (L c D M : ℕ)
    (rows : ∀ i, (rowBad i).card * D ≤
      L.choose c * (B i).card ^ c * Fintype.card Sample)
    (bound : ∀ i, (B i).card ≤ M) :
    (∀ i, (rowBad i).card * D ≤
      L.choose c * M ^ c * Fintype.card Sample) ∧
    (∑ i, (rowBad i).card) * D ≤
      Fintype.card Row * (L.choose c * M ^ c) * Fintype.card Sample := by
  have uniform : ∀ i, (rowBad i).card * D ≤
      L.choose c * M ^ c * Fintype.card Sample := by
    intro i
    exact (rows i).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bound i) c)))
  refine ⟨uniform, ?_⟩
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _i : Row, L.choose c * M ^ c * Fintype.card Sample :=
      Finset.sum_le_sum fun i _ => uniform i
    _ = _ := by simp only [sum_const, card_univ, smul_eq_mul, Nat.mul_assoc]

end Q484.Main

#print axioms Q484.Main.shift_uniform_rows
