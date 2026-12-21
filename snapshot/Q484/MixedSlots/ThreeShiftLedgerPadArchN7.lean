import Q484.MixedSlots.ThreeShiftRowsN6

namespace Q484.MixedSlots
open NumberField
open scoped NumberField Classical

theorem threeShiftLedgerPadArchN7 {F H : Type} [Field F] [NumberField F]
    {c : ℕ} {t : H → ℕ}
    (keep : ∀ i : H, Fin c → Fin (t i) → Prop)
    (raw : ∀ i, Matrix (Fin c) (Fin (t i)) F)
    (r : InfinitePlace F → ℝ) (rowHeight : ℝ) (hp : 0 ≤ rowHeight)
    (cap : ∀ v, Real.exp (r v) ≤ rowHeight)
    (arch : ∀ (v : InfinitePlace F) i a b, keep i a b →
      ‖v.embedding (raw i a b)‖ ≤ Real.exp (r v)) :
    ∀ (τ : F →+* ℂ) i a b,
      ‖τ (if keep i a b then raw i a b else 0)‖ ≤ rowHeight := by
  intro τ i a b
  by_cases h : keep i a b
  · rw [if_pos h]
    have bound := (arch (InfinitePlace.mk τ) i a b h).trans (cap _)
    rw [InfinitePlace.norm_embedding_eq] at bound
    exact bound
  · rw [if_neg h, map_zero, norm_zero]
    exact hp

#print axioms threeShiftLedgerPadArchN7
end Q484.MixedSlots
