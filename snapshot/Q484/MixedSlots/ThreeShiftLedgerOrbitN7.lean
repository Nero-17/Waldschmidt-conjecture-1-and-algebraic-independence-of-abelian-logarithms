import Q484.Quant.Galois
import Q484.MixedSlots.ThreeGridBox

namespace Q484.MixedSlots
open Q484.Quant Q484.Mixed Q484.ChartPhysical

theorem threeShiftLedgerOrbitN7 {K M A ι : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsScalarTower ℚ K M] [Algebra K ℂ]
    {d N : ℕ} [NeZero N]
    (σ : M →ₐ[K] ℂ) (σ₀ : M →ₐ[ℚ] ℂ) (same : ∀ z, σ₀ z = σ z)
    (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (values : A → ι × Fin 3 → M) (coords : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (x : Multiplicative (Fin d → ZMod N)) (kept : Finset (Multiplicative (Fin d → ZMod N)))
    (retained : ∀ (φ : M →ₐ[K] ℂ) (γ : M ≃ₐ[K] M), (∀ z, σ (γ z) = φ z) →
      ∀ r ∈ kept, ∀ i, φ (values (t (x*r)) i) =
        coords (residuePoint ((U γ).val.mulVec (x.toAdd + r.toAdd))) i)
    (γ : M ≃ₐ[K] M) :
    ∀ r ∈ kept, ∀ i, (orbitEmbedding σ₀ γ).toRingHom (values (t (x*r)) i) =
      coords (residuePoint ((U γ).val.mulVec (x.toAdd + r.toAdd))) i := by
  intro r hr i
  change σ₀ (γ (values (t (x*r)) i)) = _
  rw [same]
  exact retained (σ.comp γ.toAlgHom) γ (fun _ => rfl) r hr i

#print axioms threeShiftLedgerOrbitN7
end Q484.MixedSlots
