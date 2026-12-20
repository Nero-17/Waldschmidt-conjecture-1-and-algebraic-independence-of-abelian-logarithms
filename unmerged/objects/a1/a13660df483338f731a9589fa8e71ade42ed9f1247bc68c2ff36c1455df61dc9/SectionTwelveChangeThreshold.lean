import Q484.Curve.SectionTwelveChangePullback
import Q484.Curve.SigmaSimpleProjection

namespace Q484.Curve
open Module
noncomputable section
variable {F K V I : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup V] [Module F V]
    [IsAlgClosed F] [CharZero K] [Fintype I]

private theorem sectionTwelveCoords (n d c : I → ℕ) (σ : I → Type*)
    (a : (Σ i, σ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (J : V ≃ₗ[F] (∀ i, Fin (c i) → Fin (d i) → F))
    (i : I) (s : σ i) (k : Fin (c i)) (x : V) :
    Matrix.of (fun r p => ((LinearMap.proj p).comp
      (stackedProjection n d c σ a T J ⟨i,s⟩ (k,r))) x) =
    simpleProjection (fun t => a ⟨i,t⟩) (T i) s (J x i k) := by
  ext r p
  exact simpleProjectionL_algebraic F (fun t => a ⟨i,t⟩) (T i) s (J x i k) r p

/- The actual function-field expression used by scheme_milne_threshold_cp,
for two sets of splitting coordinates and a fixed isogeny. -/
set_option maxHeartbeats 2400000 in
theorem sectionTwelveChangeThreshold (hk : Algebra.trdeg F K ≤ 1)
    (δ : Derivation F K K) (u : K) (hu : δ u = 1)
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    (n d c m : I → ℕ) (σ τ : I → Type*) [∀ i, Fintype (σ i)] [∀ i, Fintype (τ i)]
    (a : (Σ i, σ i) → ℕ) (b : (Σ i, τ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (U : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : τ i, Fin (n i) × Fin (b ⟨i,s⟩)) → F))
    (J : V ≃ₗ[F] (∀ i, Fin (c i) → Fin (d i) → F))
    (change : ∀ i, ∃ e : σ i ≃ τ i, ∀ s, a ⟨i,s⟩ = b ⟨i,e s⟩ ∧
      ∃ (P : Matrix (Fin (n i)) (Fin (n i)) F)
        (Q : Matrix (Fin (a ⟨i,s⟩)) (Fin (b ⟨i,e s⟩)) F)
        (R : Matrix (Fin (b ⟨i,e s⟩)) (Fin (a ⟨i,s⟩)) F),
        IsUnit P ∧ Q * R = 1 ∧ R * Q = 1 ∧ ∀ x,
          simpleProjection (fun t => b ⟨i,t⟩) (U i) (e s) x =
          P * simpleProjection (fun t => a ⟨i,t⟩) (T i) s x * Q) :
    (∑ j, finrank K (Submodule.span K (Set.range (fun r p => pull
      ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r))))) *
      (a j - m j.1 * n j.1)) =
    ∑ j, finrank K (Submodule.span K (Set.range (fun r p => pull
      ((LinearMap.proj p).comp (stackedProjection n d c τ b U J j r))))) *
      (b j - m j.1 * n j.1) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨e,he⟩ := change i
  apply Fintype.sum_equiv e
  intro s
  obtain ⟨eq,P,Q,R,hp,hq,_,h⟩ := he s
  refine congrArg₂ Nat.mul ?_ (congrArg (fun v => v - m i * n i) eq)
  symm
  apply sectionTwelveChangePullback hk δ u hu pull
    (fun r p => (LinearMap.proj p).comp (stackedProjection n d c σ a T J ⟨i,s⟩ r))
    (fun r p => (LinearMap.proj p).comp (stackedProjection n d c τ b U J ⟨i,e s⟩ r)) P Q R hp hq
  intro k x
  rw [sectionTwelveCoords n d c τ b U J i (e s) k x, sectionTwelveCoords n d c σ a T J i s k x]
  exact h _

end
end Q484.Curve
