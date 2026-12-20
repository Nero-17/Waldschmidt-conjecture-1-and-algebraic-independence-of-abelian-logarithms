import Q484.TenBridge.Ganz
import Q484.Main.RationalRanks

namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section

/-- The matrix space and its rank are obtained before choosing the prime.
Ganz 1.1(1) computes the space from equations. Every basis of it, including
the empty basis, gives the same answer by the rational finite grid. -/
theorem rational_grid_all_primes (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {n m : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) :
    let B := baseChangeAbelian (AlgebraicClosure ℚ) A
    ∃ (F : FamilyGeometry B (geometricTuple A x)) (D : B.parameters (Fin n)),
      B.goodParameters D ∧ rationalBasisChart (AlgebraicClosure ℚ) A b D ∧
      let V := rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))
      ∃ r : ℕ, IsGreatest (Set.range (fun v : V =>
        (Matrix.of fun i j => v.val (i,j)).rank)) r ∧
        (∀ (s : ℕ) (basis : Basis (Fin s) ℚ V), effectiveSpaceRank (ganzFamily basis) = r) ∧
        ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
          matrixHull ℚ (fun ij : Fin n × Fin m => basisLogMatrix A b p x ij.1 ij.2) = V ∧
          structuralRank ℚ (basisLogMatrix A b p x) = r ∧
          (basisLogMatrix A b p x).rank = r := by
  intro B
  obtain ⟨F,D,hD,hb,r,hm,hp⟩ := structural_ranks refs flux seed A b x
  refine ⟨F,D,hD,hb,r,hm,?_,hp⟩
  intro s basis
  rw [effectiveSpaceRank_eq, ganzFamily_span]
  exact (hp 2).2.1 ▸ (hp 2).2.2.1

#print axioms rational_grid_all_primes
end
end Q484.Main
