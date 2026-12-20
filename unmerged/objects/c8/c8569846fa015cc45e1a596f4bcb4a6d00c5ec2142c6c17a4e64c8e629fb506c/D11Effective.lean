import Q484.TenBridge.D11Solve
import Q484.Main.RationalRanks
namespace Q484.Main
open Q484.Rank Q484.TenBridge Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module

def d11Compute {n m : ℕ} (rows : List ((Fin n × Fin m → ℚ) →ₗ[ℚ] ℚ)) : ℕ :=
  effectiveSpaceRank (d11Matrices rows)

open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
/-- Ganz supplies equations for the Lie space of the cyclic closure.
The kernel generators and generic rank are computed without a prime. -/
theorem d11_computation (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {n m : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) :
    let B := baseChangeAbelian (AlgebraicClosure ℚ) A
    ∃ (F : FamilyGeometry B (geometricTuple A x)) (D : B.parameters (Fin n)),
      B.goodParameters D ∧ rationalBasisChart (AlgebraicClosure ℚ) A b D ∧
      let V := rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))
      ∀ rows : List ((Fin n × Fin m → ℚ) →ₗ[ℚ] ℚ),
        (∀ y, y ∈ V ↔ ∀ f ∈ rows, f y = 0) →
        ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
          structuralRank ℚ (basisLogMatrix A b p x) = d11Compute rows ∧
          (basisLogMatrix A b p x).rank = d11Compute rows := by
  intro B
  obtain ⟨F,D,hD,hb,_⟩ := structural_ranks refs flux seed A b x
  refine ⟨F,D,hD,hb,?_⟩
  intro V rows he
  exact effective_ranks refs flux seed A b x (d11Matrices rows) F D hD hb
    (d11Matrices_span V rows he)
#print axioms d11_computation
end
end Q484.Main
