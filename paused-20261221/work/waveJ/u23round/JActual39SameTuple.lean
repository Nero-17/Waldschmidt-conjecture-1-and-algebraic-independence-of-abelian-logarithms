import JActual39GanzRank
import Q484.Rank.TupleAllPlaces
namespace Q484.Main
open MvPolynomial Matrix
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj

set_option maxHeartbeats 2400000 in
theorem actual39_same_tuple (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {n m : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) :
    let B := baseChangeAbelian (AlgebraicClosure ℚ) A
    ∃ (F : FamilyGeometry B (geometricTuple A x)) (D : B.parameters (Fin n)),
      B.goodParameters D ∧ rationalBasisChart (AlgebraicClosure ℚ) A b D ∧
      (∀ (p : ℕ) [Fact p.Prime]
          (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L]
          [Algebra (AlgebraicClosure ℚ) L] [NormedAlgebra ℚ_[p] L], Dense {z : L | IsAlgebraic ℚ_[p] z} →
        ∃ log : B.points →+ (Fin n → L), B.normalizedLog p D log ∧
          let Y := Matrix.of (fun i j => log (geometricTuple A x j) i)
          let T := F.columns D
          let M := Matrix.of (fun ij s => T s ij)
          let y := fun ij : Fin n × (Fin m) => Y ij.1 ij.2
          RingHom.ker (aeval y : MvPolynomial (Fin n × (Fin m)) (AlgebraicClosure ℚ) →ₐ[(AlgebraicClosure ℚ)] L) =
            Ideal.span (affineEquation (0 : Fin n × (Fin m) → (AlgebraicClosure ℚ)) '' {v | v ᵥ* M = 0}) ∧
          Algebra.trdeg (AlgebraicClosure ℚ) (IntermediateField.adjoin (AlgebraicClosure ℚ) (Set.range y)) = F.d ∧
          structuralRank (AlgebraicClosure ℚ) Y = Y.rank ∧ Y.rank = matrixSpaceRank (AlgebraicClosure ℚ) (Submodule.span (AlgebraicClosure ℚ) (Set.range T)) ∧
          structuralRank ℚ Y = matrixSpaceRank (AlgebraicClosure ℚ) (conjugateSpan (Submodule.span (AlgebraicClosure ℚ) (Set.range T)))) ∧
      let V := rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))
      ∀ {s : ℕ} (q : Basis (Fin s) ℚ V),
        effectiveSpaceRank (ganzFamily q) = actual39_generic_rank (ganzFamily q) ∧
        ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
          structuralRank ℚ (basisLogMatrix A b p x) = actual39_generic_rank (ganzFamily q) ∧
          (basisLogMatrix A b p x).rank = actual39_generic_rank (ganzFamily q) := by
  intro B
  obtain ⟨D,hD,hb,_⟩ := geometric_chart_entry (AlgebraicClosure ℚ) A b
  obtain ⟨F,htuple⟩ := tuple_all_places (abelian_from_references refs flux seed) B (geometricTuple A x) D hD
  refine ⟨F,D,hD,hb,htuple,?_⟩
  intro V s q
  refine ⟨actual39_generic_grid _,?_⟩
  rw [← actual39_generic_grid]
  exact ganz_basis_all_places (abelian_from_references refs flux seed) A b x F D hD hb q
end Q484.Main
