import Q484.Main.TupleRanks
import Q484.Rank.AnyMultiple
namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section

theorem actual38_rank_gap (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {K J : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [Fintype J] (A : AbelianVariety K) (x : J → A.points) {n : ℕ}
    (D : A.parameters (Fin n)) (hg : A.goodParameters D) :
    ∃ F : FamilyGeometry A x,
    (∃ (a : ℕ) (b : F.B.points), 0 < a ∧
      F.B.trivialExtension.pointMap F.P.trivialExtension F.f b = a • F.point ∧ F.B.cyclicDense b) ∧
    (∀ (a : ℕ), 0 < a → ∀ b : F.B.points,
      F.B.trivialExtension.pointMap F.P.trivialExtension F.f b = a • F.point → F.B.cyclicDense b) ∧
    ∀ (p : ℕ) [Fact p.Prime]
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
      structuralRank ℚ Y = matrixSpaceRank K (conjugateSpan (Submodule.span K (Set.range T))) ∧
      (Y.rank < structuralRank ℚ Y ↔ matrixSpaceRank K (Submodule.span K (Set.range T)) <
        matrixSpaceRank K (conjugateSpan (Submodule.span K (Set.range T)))) := by
  obtain ⟨F,hF⟩ := tuple_ranks refs flux seed A x D hg
  refine ⟨F, component_variety_dense F.P F.B F.f F.point F.image,
    component_variety_dense_of_multiple F.P F.B F.f F.point F.image, ?_⟩
  intro p hp L inst hzero complete closed alg norm hd
  obtain ⟨log,hl,hker,htr,hstruct,hr,hq⟩ := hF p L hd
  refine ⟨log,hl,hker,htr,hstruct,hr,hq,?_⟩
  rw [hr,hq]
end
end Q484.Main
