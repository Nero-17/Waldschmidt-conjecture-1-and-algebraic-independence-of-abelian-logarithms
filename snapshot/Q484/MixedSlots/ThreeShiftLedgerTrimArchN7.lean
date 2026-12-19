import Q484.MixedSlots.ThreeShiftLedgerPadArchN7

namespace Q484.MixedSlots
open NumberField
open scoped Classical

theorem threeShiftLedgerTrimArchN7 {F U A I : Type} [Field F] [NumberField F]
    {d : ℕ} (order : ℕ) (good : A → Prop) (charges : I → A → F)
    (radii : InfinitePlace F → ℝ)
    (arch : ∀ (v : InfinitePlace F) i y, good y →
      ‖v.embedding (charges i y)‖ ≤ Real.exp (radii v))
    (idx : U → (Fin d → ℕ) → I)
    (bad : InfinitePlace F → Finset A) (s : InfinitePlace F → ℝ)
    (localArch : ∀ (v : InfinitePlace F) u y, good y → y ∉ bad v →
      ∀ k : Fin d → ℕ, (∑ j, k j) ≤ order →
      ‖v.embedding (charges (idx u k) y)‖ ≤ Real.exp (s v)) :
    let values := fun u y k => if good y then charges (idx u k) y else 0
    (∀ (v : InfinitePlace F) u y (k : Fin d → ℕ), (∑ j, k j) ≤ order →
      ‖v.embedding (values u y k)‖ ≤ Real.exp (radii v)) ∧
    (∀ (v : InfinitePlace F) u y, y ∉ bad v → ∀ k : Fin d → ℕ,
      (∑ j, k j) ≤ order → ‖v.embedding (values u y k)‖ ≤ Real.exp (s v)) := by
  intro values
  constructor
  · intro v u y k _
    by_cases h : good y
    · simpa only [values, if_pos h] using arch v (idx u k) y h
    · simp only [values, if_neg h, map_zero, norm_zero]
      exact (Real.exp_pos _).le
  · intro v u y hy k hk
    by_cases h : good y
    · simpa only [values, if_pos h] using localArch v u y h hy k hk
    · simp only [values, if_neg h, map_zero, norm_zero]
      exact (Real.exp_pos _).le

#print axioms threeShiftLedgerTrimArchN7
end Q484.MixedSlots
