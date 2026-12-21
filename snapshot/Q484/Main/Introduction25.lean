import Q484.Main.LogarithmsRankFromATG25

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj

/-- Theorem 1.1 and its change-of-basis statement do not require a
rational simple variety. The arithmetic inputs for Corollary 1.2 are
quantified only in the final conjunct, after the logarithm conclusions. -/
theorem introduction25 (refs : ClassicalReferences)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25) :
    allPlacesUniversalLogarithm ∧ allPlacesAbelianLogarithm ∧
    (∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
      (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
      [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L],
      Dense {z : L | IsAlgebraic ℚ_[p] z} →
      ∀ (A : AbelianVariety K) (E : VectorExtension A), E.universal →
        basisLogarithmsAt K p L A E) ∧
    (∀ (A : AbelianVariety ℚ) [Module.Finite ℤ A.points], d11ClosedSimple A →
      (∀ (P : AbelianVariety ℚ)
        (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)),
        (∀ i, IsMonHom (π i)) →
        IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π) →
        d11MilneIsogeny24 P) →
      ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A) := by
  obtain ⟨flux, seed⟩ := inputsFromATG25 extension comparison boundary plane
  obtain ⟨cost, ordinary⟩ := seed
  obtain ⟨universal, abelian⟩ := logarithms_all_places refs.inputs ordinaryTargets
    (fun _ h => h.1) (fun _ h => h.2) flux (probeEuclideanTarget cost)
    ordinary id (fun _ _ => rfl)
  refine ⟨universal, abelian, ?_, ?_⟩
  · intro K _ _ _ _ p _ L _ _ _ _ _ _ hd A E hu
    exact all_places_basis_logarithms universal abelian K p L hd A E hu (refs.dimension A)
  · intro A _ simple powers
    exact d11ActualCorollary24 refs flux ⟨cost, ordinary⟩ A simple powers

#print axioms introduction25
end Q484.Main

