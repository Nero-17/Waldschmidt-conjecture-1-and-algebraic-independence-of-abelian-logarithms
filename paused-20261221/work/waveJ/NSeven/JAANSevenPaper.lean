import JZNSevenPaper
import ChartJoin

namespace Q484.Curve
open Module Q484.Rank

set_option maxHeartbeats 800000 in
theorem n7_stacked_projection_eval_finrank
    {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero K]
    {V I : Type*} [AddCommGroup V] [Module F V] [Fintype I]
    (t : K) (ht : Transcendental F t) (h : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (hd : D t = 1)
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    (n d c : I → ℕ) [∀ i, NeZero (n i)]
    (σ : I → Type*) [∀ i, Fintype (σ i)]
    (a : (Σ i, σ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F]
      ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (J : V ≃ₗ[F] (∀ i, Fin (c i) → Fin (d i) → F)) (j : Σ i, σ i) :
    finrank K (Submodule.span K (Set.range (fun r p => pull
      ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r))))) =
    finrank K (Submodule.span K (Set.range (Matrix.of fun r p => pull
      ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r)) D))) := by
  exact n7_normalized_row_eval_finrank (n7_chart_derivation_finrank t ht h D hd)
    D t hd (fun r p => pull
      ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r)))

end Q484.Curve
