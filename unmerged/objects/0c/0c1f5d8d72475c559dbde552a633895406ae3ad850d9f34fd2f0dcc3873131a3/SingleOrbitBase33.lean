import Q484.Quant.Galois

namespace Q484.CompareFull.Split
open Q484.Quant

variable {L₀ L F : Type} [Field L₀] [Field L] [Field F]
  [NumberField L₀] [NumberField L] [NumberField F]
  [Algebra L₀ L] [Algebra L F] [Algebra L₀ F]
  [tower : IsScalarTower L₀ L F] [IsScalarTower ℚ L F]

include tower

theorem singleOrbitBase33 (τ : F →ₐ[ℚ] ℂ) (γ : F ≃ₐ[L] F) :
    ((orbitEmbedding τ γ).toRingHom.comp (algebraMap L₀ F)).toRatAlgHom =
      (τ.toRingHom.comp (algebraMap L₀ F)).toRatAlgHom := by
  ext x
  change τ (γ (algebraMap L₀ F x)) = τ (algebraMap L₀ F x)
  rw [IsScalarTower.algebraMap_apply L₀ L F x, γ.commutes]

theorem singleOrbitFrame33 (τ : F →ₐ[ℚ] ℂ)
    (U : (L₀ →ₐ[ℚ] ℂ) → Matrix (Fin 2) (Fin 2) ℂ)
    (Ω : (L₀ →ₐ[ℚ] ℂ) → ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))) :
    let s := (τ.toRingHom.comp (algebraMap L₀ F)).toRatAlgHom
    ∀ γ : F ≃ₐ[L] F,
      let t := ((orbitEmbedding τ γ).toRingHom.comp (algebraMap L₀ F)).toRatAlgHom
      t = s ∧ U t = U s ∧ Ω t = Ω s := by
  intro s γ t
  have h : t = s := singleOrbitBase33 (L₀:=L₀) τ γ
  exact ⟨h, congrArg U h, congrArg Ω h⟩

theorem singleOrbitModel33 (τ : F →ₐ[ℚ] ℂ) (seq : ℕ → ℕ)
    (model : (ℕ → ℕ) → (F →ₐ[ℚ] ℂ) → (L₀ →ₐ[ℚ] ℂ) → Prop)
    (physical : ∀ σ : F →ₐ[ℚ] ℂ,
      model seq σ (σ.toRingHom.comp (algebraMap L₀ F)).toRatAlgHom) :
    ∀ γ : F ≃ₐ[L] F, model seq (orbitEmbedding τ γ)
      (τ.toRingHom.comp (algebraMap L₀ F)).toRatAlgHom := by
  intro γ
  exact (congrArg (model seq (orbitEmbedding τ γ))
    (singleOrbitBase33 (L₀:=L₀) τ γ)).mp (physical (orbitEmbedding τ γ))

#print axioms singleOrbitBase33
#print axioms singleOrbitFrame33
#print axioms singleOrbitModel33
end Q484.CompareFull.Split
