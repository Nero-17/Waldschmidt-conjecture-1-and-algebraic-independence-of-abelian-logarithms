import Q484.CrystalFull.DescendThreeLedgerN7

namespace Q484.MixedSlots
open scoped Classical

theorem threeShiftLedgerFillN7 {F K A X I : Type} [Field F] [Field K]
    [Algebra F K] [Algebra F ℂ]
    (embed : K →ₐ[F] ℂ) (good : A → Prop) (regular : X → Prop)
    (res : (K ≃ₐ[F] K) → A → X)
    (preserve : ∀ γ y, good y ↔ regular (res γ y))
    (values : A → I → K) (coords : X → I → ℂ)
    (h : ∀ (γ : K ≃ₐ[F] K) y, good y → ∀ i,
      embed (γ (values y i)) = coords (res γ y) i) :
    ∃ filled : A → I → K, ∃ seen : X → I → ℂ,
      (∀ y, good y → filled y = values y) ∧
      (∀ x, regular x → seen x = coords x) ∧
      (∀ φ : K →ₐ[F] ℂ, ∀ γ : K ≃ₐ[F] K, (∀ z, embed (γ z) = φ z) →
        ∀ y i, φ (filled y i) = seen (res γ y) i) ∧
      (∀ y, ¬ good y → filled y = 0) ∧
      (∀ x, ¬ regular x → seen x = 0) := by
  refine ⟨fun y => if good y then values y else 0,
    fun x => if regular x then coords x else 0,
    fun _ hy => if_pos hy, fun _ hx => if_pos hx, ?_,
    fun _ hy => if_neg hy, fun _ hx => if_neg hx⟩
  intro φ γ he y i
  by_cases hy : good y
  · simp only [if_pos hy, if_pos ((preserve γ y).mp hy)]
    exact (he (values y i)).symm.trans (h γ y hy i)
  · have hx : ¬ regular (res γ y) := fun hx => hy ((preserve γ y).mpr hx)
    simp only [if_neg hy, if_neg hx, Pi.zero_apply, map_zero]

#print axioms threeShiftLedgerFillN7
end Q484.MixedSlots
