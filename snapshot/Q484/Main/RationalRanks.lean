import Q484.Main.TupleRanks
import Q484.Rank.StructuralAllPlaces
import Q484.Rank.EffectiveAllPlaces

namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section

theorem structural_ranks (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {J : Type} [Fintype J] {n : ℕ} (A : AbelianVariety ℚ)
    (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin)) (x : J → A.points) :
    let B := baseChangeAbelian (AlgebraicClosure ℚ) A
    ∃ (F : FamilyGeometry B (geometricTuple A x)) (D : B.parameters (Fin n)),
      B.goodParameters D ∧ rationalBasisChart (AlgebraicClosure ℚ) A b D ∧
      let V := rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))
      ∃ r : ℕ, IsGreatest (Set.range (fun v : V =>
        (Matrix.of fun i j => v.val (i,j)).rank)) r ∧
        ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
          matrixHull ℚ (fun ij : Fin n × J => basisLogMatrix A b p x ij.1 ij.2) = V ∧
          structuralRank ℚ (basisLogMatrix A b p x) = r ∧
          (basisLogMatrix A b p x).rank = r := by
  exact structural_all_places (abelian_from_references refs flux seed) A b x

/-- Ganz Theorem 3.1 supplies a spanning family of the rational tangent
matrix space from equations. The finite-grid evaluation below is uniform
in this family and needs no prime or logarithm as input. -/
theorem effective_ranks (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {n : ℕ}
    {m s : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) (M : Fin s → Matrix (Fin n) (Fin m) ℚ)
    (F : FamilyGeometry (baseChangeAbelian (AlgebraicClosure ℚ) A) (geometricTuple A x))
    (D : (baseChangeAbelian (AlgebraicClosure ℚ) A).parameters (Fin n))
    (hD : (baseChangeAbelian (AlgebraicClosure ℚ) A).goodParameters D)
    (hb : rationalBasisChart (AlgebraicClosure ℚ) A b D)
    (hspan : Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => M i z.1 z.2) =
      rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))) :
    ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
      structuralRank ℚ (basisLogMatrix A b p x) = effectiveSpaceRank M ∧
      (basisLogMatrix A b p x).rank = effectiveSpaceRank M := by
  exact effective_all_places (abelian_from_references refs flux seed) A b x M F D hD hb hspan

#print axioms structural_ranks
#print axioms effective_ranks
end
end Q484.Main
