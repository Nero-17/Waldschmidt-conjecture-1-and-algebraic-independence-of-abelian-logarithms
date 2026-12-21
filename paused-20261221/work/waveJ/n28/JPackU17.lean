import JActualU17
namespace Q484.Main
open Q484.Unnumbered20
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section

theorem tuple_ranks_stages_with_zero (refs : ClassicalReferences) (extension : n6SpectralExtension n6CompleteTargets n6CatTargets)
    (boundary : n6PricedBoundary n6CompleteTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {K J : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [Fintype J] (A : AbelianVariety K) (x : J → A.points) {n : ℕ}
    (has : ∃ D : A.parameters (Fin n), A.goodParameters D) :
    ∃ D : A.parameters (Fin n), A.goodParameters D ∧
    ∃ F : FamilyGeometry A x,
    (∃ (a : ℕ) (b : F.B.points), 0 < a ∧
      F.B.trivialExtension.pointMap F.P.trivialExtension F.f b = a • F.point ∧ F.B.cyclicDense b ∧
      ∀ m : ℕ, 0 < m → ∃ b' : F.B.points,
        F.B.trivialExtension.pointMap F.P.trivialExtension F.f b' = (m*a) • F.point ∧
        F.B.cyclicDense b') ∧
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
      (F.d = 0 → Y = 0 ∧ Y.rank = 0 ∧ structuralRank K Y = 0) ∧ structuralRank ℚ Y = matrixSpaceRank K (conjugateSpan (Submodule.span K (Set.range T))) := by
  have flux : fixedTerminalFlux ordinaryTargets := u28OrdinaryFlux extension boundary
  obtain ⟨D,hg,F,hpos,hall,hF⟩ :=
    tuple_ranks_all_positive_stages refs extension boundary seed A x has
  refine ⟨D,hg,F,hpos,hall,?_⟩
  intro p hp L hL hch hcomp halg hK hnorm hd
  obtain ⟨log,hl,hI,hT,hr,hm,hq⟩ := hF p L hd
  refine ⟨log,hl,hI,hT,hr,hm,?_,hq⟩
  intro hz
  obtain ⟨u,_,he⟩ := F.generic (abelian_from_references refs flux seed) p hd D hg log hl
  letI : IsEmpty (Fin F.d) := ⟨fun i => Nat.not_lt_zero i.val (hz ▸ i.isLt)⟩
  have hzero : Matrix.of (fun i j => log (x j) i) = 0 := by
    ext i j
    simpa using he i j
  refine ⟨hzero,?_,?_⟩
  · rw [hzero]
    simp
  · rw [hr, hzero]
    simp

end
end Q484.Main
