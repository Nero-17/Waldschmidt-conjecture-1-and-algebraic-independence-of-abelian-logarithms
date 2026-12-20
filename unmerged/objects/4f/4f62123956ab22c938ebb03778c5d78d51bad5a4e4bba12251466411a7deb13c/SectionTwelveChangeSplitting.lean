import Q484.Curve.SectionTwelveChangeThreshold
import Q484.Curve.SectionTwelveSplit

namespace Q484.Curve
open Module
open scoped TensorProduct
variable {F K V I : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup V] [Module F V]
    [IsAlgClosed F] [CharZero F] [CharZero K] [Fintype I]

/- §12.9. For a fixed isogeny, compare the sums attached to two arbitrary splittings
of each endomorphism algebra and compatible bases of its tangent representation. -/
set_option maxHeartbeats 2400000 in
theorem sectionTwelveChangeSplitting (hk : Algebra.trdeg F K ≤ 1)
    (δ : Derivation F K K) (u : K) (hu : δ u = 1)
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    (n d c m : I → ℕ) [∀ i, NeZero (n i)] (σ τ : I → Type*) [∀ i, Fintype (σ i)] [∀ i, Fintype (τ i)]
    (a : (Σ i, σ i) → ℕ) (b : (Σ i, τ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (U : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : τ i, Fin (n i) × Fin (b ⟨i,s⟩)) → F))
    (J : V ≃ₗ[F] (∀ i, Fin (c i) → Fin (d i) → F))
    (D : I → Type*) [∀ i, Ring (D i)] [∀ i, Algebra ℚ (D i)]
    (ρ : ∀ i, D i → Module.End F (Fin (d i) → F))
    (W : ∀ i, (F ⊗[ℚ] D i) ≃ₐ[F] (σ i → Matrix (Fin (n i)) (Fin (n i)) F))
    (W' : ∀ i, (F ⊗[ℚ] D i) ≃ₐ[F] (τ i → Matrix (Fin (n i)) (Fin (n i)) F))
    (act : ∀ i t s x, simpleProjection (fun r => a ⟨i,r⟩) (T i) s (ρ i t x) =
      W i ((1 : F) ⊗ₜ[ℚ] t) s * simpleProjection (fun r => a ⟨i,r⟩) (T i) s x)
    (act' : ∀ i t s x, simpleProjection (fun r => b ⟨i,r⟩) (U i) s (ρ i t x) =
      W' i ((1 : F) ⊗ₜ[ℚ] t) s * simpleProjection (fun r => b ⟨i,r⟩) (U i) s x) :
    (∑ j, finrank K (Submodule.span K (Set.range (fun r p => pull
      ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r))))) *
      (a j - m j.1 * n j.1)) =
    ∑ j, finrank K (Submodule.span K (Set.range (fun r p => pull
      ((LinearMap.proj p).comp (stackedProjection n d c τ b U J j r))))) *
      (b j - m j.1 * n j.1) := by
  apply sectionTwelveChangeThreshold hk δ u hu pull n d c m σ τ a b T U J
  intro i
  exact sectionTwelveSplit (fun r => a ⟨i,r⟩) (fun r => b ⟨i,r⟩)
    (T i) (U i) (ρ i) (W i) (W' i) (act i) (act' i)

end Q484.Curve
