import Q484.MixedSlots.ThreeShiftRowsN6

namespace Q484.MixedSlots
open Q484.Local Q484.Smooth
open scoped NumberField Classical

theorem threeShiftLedgerPadClearN7 {F H : Type} [Field F] [NumberField F]
    {t : H → ℕ} {c : ℕ}
    (keep : ∀ i : H, Fin c → Fin (t i) → Prop)
    (raw : ∀ i, Matrix (Fin c) (Fin (t i)) F)
    (den : Ideal (𝓞 F))
    (clear : ∀ i a b, keep i a b → IdealClears den (raw i a b)) :
    ∀ i a b, IdealClears den (if keep i a b then raw i a b else 0) := by
  intro i a b
  by_cases h : keep i a b
  · rw [if_pos h]
    exact clear i a b h
  · rw [if_neg h]
    exact fun _ _ => ⟨0, by simp⟩

#print axioms threeShiftLedgerPadClearN7
end Q484.MixedSlots
