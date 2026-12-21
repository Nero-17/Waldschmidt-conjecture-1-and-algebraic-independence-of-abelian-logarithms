import Q484.MixedSlots.ThreeShiftLedgerTReadN7

namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.JointCrystal Q484.Mixed Q484.FourierCut MvPolynomial

theorem threeShiftLedgerUniqueN7 {K M ι : Type} [Field K] [Field M]
    [Algebra K M] [Algebra K ℂ] {N d : ℕ} [NeZero N]
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (σ : M →ₐ[K] ℂ)
    (values actual : Multiplicative (Fin d → ZMod N) → ι × Fin 3 → M)
    (seen table coords : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (regular : (Fin d → Fin N) → Prop)
    (hs : ∀ x, regular x → seen x = coords x)
    (ht : ∀ x, regular x → table x = coords x)
    (read : ∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
      ∀ y i, φ (values y i) = seen (residuePoint ((U γ).val.mulVec y.toAdd)) i)
    (direct : ∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
      ∀ y i, φ (actual y i) = table (residuePoint ((U γ).val.mulVec y.toAdd)) i)
    (y : Multiplicative (Fin d → ZMod N)) (hy : regular (residuePoint y.toAdd)) :
    values y = actual y ∧
      ∀ {V : Type} (x : V → M) (p : MvPolynomial V (MvPolynomial (ι × Fin 3) K)),
        eval x (MvPolynomial.map (eval₂Hom (algebraMap K M) (values y)) p) =
        eval x (MvPolynomial.map (eval₂Hom (algebraMap K M) (actual y)) p) := by
  have eq : values y = actual y := by
    funext i
    apply σ.injective
    change σ (values y i) = σ (actual y i)
    rw [read σ 1 (fun _ => rfl), direct σ 1 (fun _ => rfl), map_one, Units.val_one,
      Matrix.one_mulVec, hs _ hy, ht _ hy]
  exact ⟨eq, fun {_} _ _ => by rw [eq]⟩

#print axioms threeShiftLedgerUniqueN7
end Q484.MixedSlots
