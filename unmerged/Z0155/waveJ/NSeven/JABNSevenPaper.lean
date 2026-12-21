import JAANSevenPaper
import JUNSevenChart
import JABNSevenPlane
import ChartJoin

namespace Q484.Curve
open Module Q484.Rank

set_option maxHeartbeats 800000 in
theorem n7_stacked_specialized_rank
    {F K L : Type} [Field L] [Field F] [Field K] [Algebra F K] [CharZero K]
    {V I : Type*} [AddCommGroup V] [Module F V] [Fintype I]
    (t : K) (ht : Transcendental F t) (h : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (hd : D t = 1) (φ : K →+* L)
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    (n d c : I → ℕ) [∀ i, NeZero (n i)]
    (σ : I → Type*) [∀ i, Fintype (σ i)]
    (a : (Σ i, σ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F]
      ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (J : V ≃ₗ[F] (∀ i, Fin (c i) → Fin (d i) → F)) (j : Σ i, σ i) :
    let A := Matrix.of fun r p => pull
      ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r)) D
    (∀ r p, (A.map φ) r p = φ (pull
      ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r)) D)) ∧
    finrank K (Submodule.span K (Set.range (fun r p => pull
      ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r))))) =
      (A.map φ).rank := by
  classical
  intro A
  refine ⟨fun _ _ => rfl, ?_⟩
  rw [n7_stacked_projection_eval_finrank t ht h D hd pull n d c σ a T J j]
  change finrank K (Submodule.span K (Set.range A)) = (A.map φ).rank
  rw [n7_rank_map_field φ A]
  exact (n7_stacked_rank_as_rows A).symm

end Q484.Curve
