import JActual39ChangeFamily
import JActual39TupleGrid
namespace Q484.Main
open MvPolynomial Matrix
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj

set_option maxHeartbeats 2400000 in
theorem actual39_family_grid (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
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
      ∀ {s t : ℕ} (M : Fin s → Matrix (Fin n) (Fin m) ℚ) (q : Basis (Fin t) ℚ V),
        Submodule.span ℚ (Set.range fun j (z : Fin n × Fin m) => M j z.1 z.2) = V →
        (∃ C : Matrix (Fin t) (Fin s) ℚ, ∀ j u v, M j u v = ∑ i, C i j * ganzFamily q i u v) ∧
        (∃ B : Matrix (Fin s) (Fin t) ℚ, ∀ i u v, ganzFamily q i u v = ∑ j, B j i * M j u v) ∧
        actual39_generic_rank M = actual39_generic_rank (ganzFamily q) ∧
        ∃ c : Fin s → Fin (min n m + 1),
          let Y := ∑ i, ((c i).val : ℚ) • M i
          Y.rank = actual39_generic_rank M ∧ Y.rank = matrixSpaceRank ℚ V ∧
          ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
            structuralRank ℚ (basisLogMatrix A b p x) = Y.rank ∧
            (basisLogMatrix A b p x).rank = Y.rank := by
  intro B
  obtain ⟨F,D,hD,hb,htuple,hall⟩ := actual39_same_tuple refs flux seed A b x
  refine ⟨F,D,hD,hb,htuple,?_⟩
  intro V s t M q hM
  obtain ⟨hC,hB⟩ := (actual39_compare_family q M).mp hM
  have hr : actual39_generic_rank M = matrixSpaceRank ℚ V := by
    rw [← actual39_generic_grid, effectiveSpaceRank_eq, hM]
  have he := hr.trans (actual39_ganz_basis q).symm
  obtain ⟨c,hc,_,_⟩ := actual39_grid_witness M
  have hy := hc.trans (actual39_generic_grid M)
  refine ⟨hC,hB,he,c,hy,hy.trans hr,?_⟩
  intro p hp
  obtain ⟨hd,hs,hm⟩ := (hall q).2 p
  exact ⟨hd,hs.trans (hy.trans he).symm,hm.trans (hy.trans he).symm⟩
end Q484.Main
