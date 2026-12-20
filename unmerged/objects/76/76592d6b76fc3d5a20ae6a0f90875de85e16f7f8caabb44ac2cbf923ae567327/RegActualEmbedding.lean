import Q484.Quant.Galois
namespace Q484.Signed
open Q484.Quant
open scoped Classical
variable {F Base L : Type} [Field F] [NumberField F] [Field Base] [NumberField Base]
  [Algebra Base F] [IsScalarTower ℚ Base F] [FiniteDimensional Base F] [IsGalois Base F]

theorem regActualConjugate (τ φ : F →ₐ[ℚ] ℂ)
    (h : ∀ a : Base, φ (algebraMap Base F a) = τ (algebraMap Base F a)) :
    ∃ g : F ≃ₐ[Base] F, orbitEmbedding τ g = φ := by
  letI : Algebra Base ℂ := (τ.toRingHom.comp (algebraMap Base F)).toAlgebra
  let t : F →ₐ[Base] ℂ := { τ.toRingHom with commutes' := fun _ => rfl }
  let f : F →ₐ[Base] ℂ := { φ.toRingHom with commutes' := h }
  have hb : Function.Bijective (fun g : F ≃ₐ[Base] F => t.comp g.toAlgHom) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · intro a b he
      exact AlgEquiv.ext fun x => t.injective (DFunLike.congr_fun he x)
    · rw [AlgHom.card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  obtain ⟨g,hg⟩ := hb.surjective f
  exact ⟨g,AlgHom.ext fun x => DFunLike.congr_fun hg x⟩

theorem regActualEmbedding [Algebra Base ℂ] (τ : F →ₐ[ℚ] ℂ)
    (hτ : ∀ a : Base, τ (algebraMap Base F a) = algebraMap Base ℂ a)
    (φ : F →ₐ[Base] ℂ) :
    ∃ g : F ≃ₐ[Base] F, orbitEmbedding τ g = φ.restrictScalars ℚ :=
  regActualConjugate τ _ (fun a => (φ.commutes a).trans (hτ a).symm)

end Q484.Signed
