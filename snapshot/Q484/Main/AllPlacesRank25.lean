import Q484.Main.LogarithmsRankFromATG25

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.Crystal.NeroFirstCopy
open CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj

/-- The theorems for all places and the rank formula use a single
application of the spectral inputs, independent of the prime. -/
theorem logarithmsRankFromATG25 (refs : ClassicalReferences)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25)
    (A : AbelianVariety ℚ) (simple : d11ClosedSimple A)
    [Module.Finite ℤ A.points]
    (milne : ∀ (P : AbelianVariety ℚ)
      (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π) →
      d11MilneIsogeny24 P) :
    allPlacesUniversalLogarithm ∧ allPlacesAbelianLogarithm ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A := by
  obtain ⟨flux, seed⟩ := inputsFromATG25 extension comparison boundary plane
  have rank := d11ActualCorollary24 refs flux seed A simple milne
  obtain ⟨cost, ordinary⟩ := seed
  obtain ⟨universal, abelian⟩ := logarithms_all_places refs.inputs ordinaryTargets
    (fun _ h => h.1) (fun _ h => h.2) flux (probeEuclideanTarget cost)
    ordinary id (fun _ _ => rfl)
  exact ⟨universal, abelian, rank⟩

#print axioms logarithmsRankFromATG25
end Q484.Main

