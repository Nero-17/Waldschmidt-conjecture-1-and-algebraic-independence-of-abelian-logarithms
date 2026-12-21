import Q484.MixedSlots.ThreeShiftLedgerPreserveN7
namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.JointCrystal Q484.Mixed Q484.FourierCut
open scoped Classical

theorem threeGridZeroRegularN7 {K F A ι : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
    {d N : ℕ} [NeZero N] (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (σ : F →ₐ[K] ℂ) (values : A → ι → F) (coords : (Fin d → Fin N) → ι → ℂ)
    (good : A → Prop) (regular : (Fin d → Fin N) → Prop)
    (preserve : ∀ γ : F ≃ₐ[K] F, ∀ y, good y ↔
      regular (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd))
    (read : ∀ φ : F →ₐ[K] ℂ, ∀ γ : F ≃ₐ[K] F, (∀ z, σ (γ z) = φ z) →
      ∀ y, good y → ∀ i, φ (values y i) =
        coords (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i) :
    let padded := fun y i => if good y then values y i else 0
    let seen := fun x i => if regular x then coords x i else 0
    (∀ x, regular x → seen x = coords x) ∧
    (∀ y, ¬ good y → padded y = 0) ∧
    ∀ φ : F →ₐ[K] ℂ, ∀ γ : F ≃ₐ[K] F, (∀ z, σ (γ z) = φ z) →
      ∀ y i, φ (padded y i) = seen (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i := by
  intro padded seen
  refine ⟨fun x hx => ?_,fun y hy => ?_,?_⟩
  · funext i
    exact if_pos hx
  · funext i
    exact if_neg hy
  intro φ γ hγ y i
  by_cases hy : good y
  · simpa only [padded,seen,if_pos hy,if_pos ((preserve γ y).mp hy)] using read φ γ hγ y hy i
  · simp only [padded,seen,if_neg hy,if_neg (mt (preserve γ y).mpr hy),map_zero]

#print axioms threeGridZeroRegularN7
end Q484.MixedSlots
