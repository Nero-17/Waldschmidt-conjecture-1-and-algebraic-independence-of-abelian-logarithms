import Q484.Curve.SectionTwelveSplitModel
import Q484.Curve.SectionTwelveChangeSplitting
namespace Q484.Curve
open Module CategoryTheory Q484.Geometry Q484.Rank
open scoped TensorProduct CategoryTheory.MonObj Matrix
attribute [local instance] fieldPointModule endTensorModule endRatAlgebra
variable {F k : Type} [Field k] [Field F] [Algebra k F] {K V I : Type*} [Field K] [Algebra F K] [AddCommGroup V] [Module F V]
    [IsAlgClosed F] [CharZero F] [CharZero K] [Fintype I]

/- §12.9. For a fixed isogeny, compare the sums attached to two arbitrary splittings
of each endomorphism algebra and compatible bases of its tangent representation. -/
set_option maxHeartbeats 2400000 in
theorem sectionTwelveChangeIntegralN7 (hk : Algebra.trdeg F K ≤ 1)
    (δ : Derivation F K K) (u : K) (hu : δ u = 1)
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    (n d c m : I → ℕ) [∀ i, NeZero (n i)] (σ τ : I → Type*) [∀ i, Fintype (σ i)] [∀ i, Fintype (τ i)]
    (a : (Σ i, σ i) → ℕ) (b : (Σ i, τ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (U : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : τ i, Fin (n i) × Fin (b ⟨i,s⟩)) → F))
    (J : V ≃ₗ[F] (∀ i, Fin (c i) → Fin (d i) → F))
    (A : I → AbelianVariety F) (Bfac : I → AbelianVariety k)
    (iso : ∀ i, (A i).variety ≅ ambientBase (Bfac i).variety F)
    [∀ i, IsMonHom (iso i).hom] [∀ i, IsMonHom (iso i).inv]
    (Cfac : ∀ i, (A i).parameters (Fin (d i))) (hgfac : ∀ i, (A i).goodParameters (Cfac i))
    (D : I → Type*) [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)]
    (R : ∀ i, (ℚ ⊗[ℤ] fieldEndRing (Bfac i) F) ≃ₐ[ℚ] D i)
    (W : ∀ i, (F ⊗[ℚ] D i) ≃ₐ[F] (σ i → Matrix (Fin (n i)) (Fin (n i)) F))
    (W' : ∀ i, (F ⊗[ℚ] D i) ≃ₐ[F] (τ i → Matrix (Fin (n i)) (Fin (n i)) F))
    (hT : ∀ (j : Σ i, σ i) (b : Fin (a j))
        (g : (Bfac j.1).variety ⟶ (Bfac j.1).variety) [IsMonHom g],
      (Matrix.of fun v k => T j.1 (Pi.single k 1) ⟨j.2,v,b⟩) *
        (A j.1).trivialExtension.coordinateMatrix (Cfac j.1)
          ((A j.1).trivial_goodParameters (Cfac j.1) (hgfac j.1))
          ((Cfac j.1).pull (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g))) =
      W j.1 ((1 : F) ⊗ₜ[ℚ] R j.1 (rationalTensor (fieldEndRing (Bfac j.1) F)
        (fieldEnd (Bfac j.1) F g))) j.2 * (Matrix.of fun v k => T j.1 (Pi.single k 1) ⟨j.2,v,b⟩))
    (hU : ∀ (j : Σ i, τ i) (r : Fin (b j))
        (g : (Bfac j.1).variety ⟶ (Bfac j.1).variety) [IsMonHom g],
      (Matrix.of fun v k => U j.1 (Pi.single k 1) ⟨j.2,v,r⟩) *
        (A j.1).trivialExtension.coordinateMatrix (Cfac j.1)
          ((A j.1).trivial_goodParameters (Cfac j.1) (hgfac j.1))
          ((Cfac j.1).pull (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g))) =
      W' j.1 ((1 : F) ⊗ₜ[ℚ] R j.1 (rationalTensor (fieldEndRing (Bfac j.1) F)
        (fieldEnd (Bfac j.1) F g))) j.2 * (Matrix.of fun v k => U j.1 (Pi.single k 1) ⟨j.2,v,r⟩)) :
    (∑ j, finrank K (Submodule.span K (Set.range (fun r p => pull
      ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r))))) *
      (a j - m j.1 * n j.1)) =
    ∑ j, finrank K (Submodule.span K (Set.range (fun r p => pull
      ((LinearMap.proj p).comp (stackedProjection n d c τ b U J j r))))) *
      (b j - m j.1 * n j.1) := by
  apply sectionTwelveChangeThreshold hk δ u hu pull n d c m σ τ a b T U J
  intro i
  exact sectionTwelveSplitModel (A i) (Bfac i) (iso i) (Cfac i) (hgfac i) (R i) (W i)
    (fun s => a ⟨i,s⟩) (T i) (fun s => hT ⟨i,s⟩)
    (W' i) (fun s => b ⟨i,s⟩) (U i) (fun s => hU ⟨i,s⟩)

#print axioms sectionTwelveChangeIntegralN7
end Q484.Curve
