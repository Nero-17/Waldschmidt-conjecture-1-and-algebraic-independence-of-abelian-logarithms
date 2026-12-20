import Q484.CompareFull.MovingHeight

namespace Q484.MixedSlots
open Q484.General Q484.CompareFull

theorem threeShiftFixedBoundsN6 {L I : Type} [Field L] [NumberField L] [Finite I]
    (h : I → L) :
    ∃ c₀ : ℕ, 0 < c₀ ∧ ∃ b : ℝ, 1 ≤ b ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra L F],
        (∀ i, (c₀:F) * algebraMap L F (h i) ∈ (integralClosure ℤ F).toSubring) ∧
        (∀ ψ : F →+* ℂ, ∀ i, ‖ψ (algebraMap L F (h i))‖ ≤ b) := by
  letI := Fintype.ofFinite I
  obtain ⟨c,b,hc,hd,_,ha⟩ := movingDirection_bounds (fun i (_ : Unit) => h i)
  refine ⟨c,hc,max 1 b,le_max_left _ _,?_⟩
  intro F _ _ _
  exact movingHeightMap (algebraMap L F) h (fun i => hd i ())
    (fun ψ i => (ha ψ i ()).trans (le_max_right _ _))

#print axioms threeShiftFixedBoundsN6
end Q484.MixedSlots
