import JABNSevenPaper

namespace Q484.Curve
open Module Q484.Rank

set_option maxHeartbeats 1600000 in
theorem n7_both_splits_specialized_rank
    {F K L : Type} [Field L] [Field F] [Field K] [Algebra F K] [CharZero K]
    {V I : Type*} [AddCommGroup V] [Module F V] [Fintype I]
    (t : K) (ht : Transcendental F t) (h : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (hd : D t = 1) (φ : K →+* L)
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    (n d c : I → ℕ) [∀ i, NeZero (n i)]
    (σ τ : I → Type*) [∀ i, Fintype (σ i)] [∀ i, Fintype (τ i)]
    (a : (Σ i, σ i) → ℕ) (b : (Σ i, τ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F]
      ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (U : ∀ i, (Fin (d i) → F) ≃ₗ[F]
      ((Σ s : τ i, Fin (n i) × Fin (b ⟨i,s⟩)) → F))
    (J : V ≃ₗ[F] (∀ i, Fin (c i) → Fin (d i) → F)) (i : I) :
    (∀ s : σ i, let j : Σ k, σ k := ⟨i,s⟩
      finrank K (Submodule.span K (Set.range (fun r p => pull
        ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r))))) =
        ((Matrix.of fun r p => pull
          ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r)) D).map φ).rank) ∧
    (∀ s : τ i, let j : Σ k, τ k := ⟨i,s⟩
      finrank K (Submodule.span K (Set.range (fun r p => pull
        ((LinearMap.proj p).comp (stackedProjection n d c τ b U J j r))))) =
        ((Matrix.of fun r p => pull
          ((LinearMap.proj p).comp (stackedProjection n d c τ b U J j r)) D).map φ).rank) := by
  exact ⟨fun s => (n7_stacked_specialized_rank t ht h D hd φ pull n d c σ a T J ⟨i,s⟩).2,
    fun s => (n7_stacked_specialized_rank t ht h D hd φ pull n d c τ b U J ⟨i,s⟩).2⟩

end Q484.Curve
