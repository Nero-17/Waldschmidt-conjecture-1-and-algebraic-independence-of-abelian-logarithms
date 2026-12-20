import Q484.Unnumbered.RectSubgroup
import Q484.Stopping.IndexCard

namespace Q484.Tensor

theorem rectSize {N m : ℕ} [NeZero N] [NeZero m] (hm : m ∣ N) (H : ℤ)
    [Fintype (rectSubgroup hm H)] :
    Fintype.card (Multiplicative (Fin 3 × Fin 3 → ZMod N)) = N^9 ∧
    Fintype.card (Multiplicative (rectSubgroup hm H) × Fin m) = N^9 := by
  have h : Fintype.card (Multiplicative (Fin 3 × Fin 3 → ZMod N)) = N^9 := by
    rw [Fintype.card_congr (Multiplicative.toAdd :
      Multiplicative (Fin 3 × Fin 3 → ZMod N) ≃ (Fin 3 × Fin 3 → ZMod N)),
      Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin]
  refine ⟨h, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm,
    ← Q484.Stopping.index_card_multiplicative _ m (rectSubgroup_index hm H), h]

#print axioms rectSize
end Q484.Tensor
