import Q484.MixedSlots.ThreeGridSeries

namespace Q484.ChartPhysical
open Q484.Mixed Q484.FourierCut
open scoped Classical

theorem threeGridZeroPadStrongN7 {K F A ι : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
    {d N : ℕ} [NeZero N] (σ : F →ₐ[K] ℂ)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (values : A → ι → F) (coords : (Fin d → Fin N) → ι → ℂ)
    (good : A → Prop) (regular : (Fin d → Fin N) → Prop)
    (preserve : ∀ γ : F ≃ₐ[K] F, ∀ y, good y ↔
      regular (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd))
    (read : ∀ φ : F →ₐ[K] ℂ, ∀ γ : F ≃ₐ[K] F, (∀ z, σ (γ z) = φ z) →
      ∀ y, good y → ∀ i, φ (values y i) =
        coords (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i) :
    ∃ v : A → ι → F, ∃ c : (Fin d → Fin N) → ι → ℂ,
      (∀ x, regular x → c x = coords x) ∧
      (∀ x, ¬ regular x → c x = 0) ∧
      (∀ y, good y → v y = values y) ∧
      ∀ φ : F →ₐ[K] ℂ, ∀ γ : F ≃ₐ[K] F, (∀ z, σ (γ z) = φ z) →
        ∀ y i, φ (v y i) = c (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i := by
  refine ⟨fun y => if good y then values y else 0,
    fun x => if regular x then coords x else 0, fun x hx => if_pos hx, fun _ hx => if_neg hx,
    fun y hy => if_pos hy, ?_⟩
  intro φ γ h y i
  by_cases hy : good y
  · simp only [if_pos hy, if_pos ((preserve γ y).mp hy)]
    exact read φ γ h y hy i
  · simp only [if_neg hy, if_neg (mt (preserve γ y).mpr hy), Pi.zero_apply, map_zero]

#print axioms threeGridZeroPadStrongN7
end Q484.ChartPhysical

