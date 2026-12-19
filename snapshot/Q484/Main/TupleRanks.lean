import Q484.Main.SectionOne
import Q484.Rank.TupleAllPlaces
import Q484.OneEquation.OrdinaryTargets

namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section

theorem abelian_from_references (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    allPlacesAbelianLogarithm := by
  obtain ⟨cost,h⟩ := seed
  exact (logarithms_all_places refs.inputs ordinaryTargets (fun _ ht => ht.1)
    (fun _ ht => ht.2) flux (probeEuclideanTarget cost) h id (fun _ _ => rfl)).2

/-- The same connected cyclic closure and tangent inclusion work at all places. -/
theorem tuple_ranks (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {K J : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [Fintype J] (A : AbelianVariety K) (x : J → A.points) {n : ℕ}
    (D : A.parameters (Fin n)) (hg : A.goodParameters D) :
    ∃ F : FamilyGeometry A x, ∀ (p : ℕ) [Fact p.Prime]
      (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L]
      [Algebra K L] [NormedAlgebra ℚ_[p] L], Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∃ log : A.points →+ (Fin n → L), A.normalizedLog p D log ∧
      let Y := Matrix.of (fun i j => log (x j) i)
      let T := F.columns D
      let M := Matrix.of (fun ij s => T s ij)
      let y := fun ij : Fin n × J => Y ij.1 ij.2
      RingHom.ker (aeval y : MvPolynomial (Fin n × J) K →ₐ[K] L) =
        Ideal.span (affineEquation (0 : Fin n × J → K) '' {v | v ᵥ* M = 0}) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = F.d ∧
      structuralRank K Y = Y.rank ∧ Y.rank = matrixSpaceRank K (Submodule.span K (Set.range T)) ∧
      structuralRank ℚ Y = matrixSpaceRank K (conjugateSpan (Submodule.span K (Set.range T))) := by
  exact tuple_all_places (abelian_from_references refs flux seed) A x D hg

#print axioms abelian_from_references
#print axioms tuple_ranks
end
end Q484.Main
