import Q484.Smooth.IdealNorm

namespace Q484.MixedSlots
open Q484.Smooth
open scoped NumberField Classical

theorem threeShiftLedgerTrimClearN7 {F U A I : Type} [Field F] [NumberField F]
    {d : ℕ} (order : ℕ) (den : Ideal (𝓞 F)) (good : A → Prop)
    (charges : I → A → F)
    (clear : ∀ i y, good y → IdealClears den (charges i y))
    (idx : U → (Fin d → ℕ) → I) :
    ∀ (u : U) (y : A) (k : Fin d → ℕ), (∑ j, k j) ≤ order →
      IdealClears den (if good y then charges (idx u k) y else 0) := by
  intro u y k _
  by_cases h : good y
  · rw [if_pos h]
    exact clear (idx u k) y h
  · rw [if_neg h]
    exact fun _ _ => ⟨0, by simp⟩

#print axioms threeShiftLedgerTrimClearN7
end Q484.MixedSlots
