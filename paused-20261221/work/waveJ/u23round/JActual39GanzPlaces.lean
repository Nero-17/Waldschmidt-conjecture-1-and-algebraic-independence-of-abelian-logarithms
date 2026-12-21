import JActual39GanzRank
namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj

/-- Ganz 1.1(1) computes the generic rank from group equations,
operations and rational generators. Here the connected component is
the one in FamilyGeometry.image, with the tuple in the power A^m
(Ganz 3.1, p. 9 and §3.5, p. 16). The rank formula accepts every
rational basis of the resulting space, including a row-reduced basis. -/
theorem actual39_ganz_places (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {n m : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) :
    let B := baseChangeAbelian (AlgebraicClosure ℚ) A
    ∃ (F : FamilyGeometry B (geometricTuple A x)) (D : B.parameters (Fin n)),
      B.goodParameters D ∧ rationalBasisChart (AlgebraicClosure ℚ) A b D ∧
      let V := rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))
      ∀ {s : ℕ} (q : Basis (Fin s) ℚ V),
        effectiveSpaceRank (ganzFamily q) = actual39_generic_rank (ganzFamily q) ∧
        ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
          structuralRank ℚ (basisLogMatrix A b p x) = actual39_generic_rank (ganzFamily q) ∧
          (basisLogMatrix A b p x).rank = actual39_generic_rank (ganzFamily q) := by
  intro B
  obtain ⟨F,D,hD,hb,_⟩ := rational_places (abelian_from_references refs flux seed) A b x
  refine ⟨F,D,hD,hb,?_⟩
  intro V s q
  refine ⟨actual39_generic_grid _,?_⟩
  rw [← actual39_generic_grid]
  exact ganz_basis_all_places (abelian_from_references refs flux seed) A b x F D hD hb q
end Q484.Main
