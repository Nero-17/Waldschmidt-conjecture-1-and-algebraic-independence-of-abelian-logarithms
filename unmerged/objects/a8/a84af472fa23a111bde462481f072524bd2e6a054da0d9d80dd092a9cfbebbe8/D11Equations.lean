import Q484.TenBridge.RationalGrid
import Q484.TenBridge.Span

namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section

theorem d11_span_by_equations {E : Type} [AddCommGroup E] [Module ℚ E]
    {s : ℕ} (v : Fin s → E) (V : Submodule ℚ E)
    (h : ∀ f : E →ₗ[ℚ] ℚ, (∀ i, f (v i) = 0) ↔ ∀ x ∈ V, f x = 0) :
    Submodule.span ℚ (Set.range v) = V := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro f hf
    exact (h f).mpr ((Submodule.mem_dualAnnihilator f).mp hf) i
  · intro x hx
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro f hf
    apply (h f).mp _ x hx
    intro i
    exact (Submodule.mem_dualAnnihilator f).mp hf (v i)
      (Submodule.subset_span (Set.mem_range_self i))

/-- The rational equations of the computed tangent space suffice. The
output vectors may be redundant or empty. No local logarithm is an input
to the finite rank computation. -/
theorem d11_equations_all_primes (refs : ClassicalReferences)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {n m : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) :
    let B := baseChangeAbelian (AlgebraicClosure ℚ) A
    ∃ (F : FamilyGeometry B (geometricTuple A x)) (D : B.parameters (Fin n)),
      B.goodParameters D ∧ rationalBasisChart (AlgebraicClosure ℚ) A b D ∧
      let V := rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))
      ∀ (s : ℕ) (M : Fin s → Matrix (Fin n) (Fin m) ℚ),
        (∀ f : (Fin n × Fin m → ℚ) →ₗ[ℚ] ℚ,
          (∀ i, f (fun z => M i z.1 z.2) = 0) ↔ ∀ y ∈ V, f y = 0) →
        ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
          structuralRank ℚ (basisLogMatrix A b p x) = effectiveSpaceRank M ∧
          (basisLogMatrix A b p x).rank = effectiveSpaceRank M := by
  intro B
  obtain ⟨F,D,hD,hb,r,_,hp⟩ := structural_ranks refs flux seed A b x
  refine ⟨F,D,hD,hb,?_⟩
  intro V s M h p inst
  have hs := d11_span_by_equations (fun i (z : Fin n × Fin m) => M i z.1 z.2) V h
  exact effective_ranks refs flux seed A b x M F D hD hb hs p

#print axioms d11_equations_all_primes
end
end Q484.Main

