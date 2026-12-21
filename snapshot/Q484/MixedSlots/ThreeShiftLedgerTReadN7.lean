import Q484.MixedSlots.ThreeGridTowerAllN7

namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.JointCrystal Q484.Mixed Q484.FourierCut

theorem threeShiftLedgerTReadN7 {K M A ι : Type} [Field K] [Field M]
    [Algebra K M] [Algebra K ℂ] {N d : ℕ} [NeZero N]
    (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (σ : M →ₐ[K] ℂ)
    (values : A → ι × Fin 3 → M) (c : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (read : ∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
        ∀ y i, φ (values y i) = c (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i) :
    ∀ (γ : M ≃ₐ[K] M) y i j,
      γ (values y (i,j)) = values (threeGridAction t (U γ) y) (i,j) := by
  intro γ y i j
  apply σ.injective
  have h := read (σ.comp γ.toAlgHom) γ (fun _ => rfl) y (i,j)
  have h₁ := read σ 1 (fun _ => rfl) (threeGridAction t (U γ) y) (i,j)
  have one_act : ∀ a, threeGridAction t (U 1) a = a := by
    intro a
    simp [threeGridAction]
  rw [one_act] at h₁
  exact h.trans h₁.symm

#print axioms threeShiftLedgerTReadN7
end Q484.MixedSlots
