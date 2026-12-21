import JActual39KernelRanks
namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section

open MvPolynomial

def actual39_jacobian {n m r : ℕ}
    (eqns : Fin r → MvPolynomial (Fin n × Fin m) ℚ)
    (origin : Fin n × Fin m → ℚ) : Matrix (Fin r) (Fin n × Fin m) ℚ :=
  Matrix.of fun i z => MvPolynomial.eval origin (MvPolynomial.pderiv z (eqns i))

theorem actual39_equations_ranks (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {n : ℕ}
    {m r : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) (eqns : Fin r → MvPolynomial (Fin n × Fin m) ℚ)
    (origin : Fin n × Fin m → ℚ)
    (F : FamilyGeometry (baseChangeAbelian (AlgebraicClosure ℚ) A) (geometricTuple A x))
    (D : (baseChangeAbelian (AlgebraicClosure ℚ) A).parameters (Fin n))
    (hD : (baseChangeAbelian (AlgebraicClosure ℚ) A).goodParameters D)
    (hb : rationalBasisChart (AlgebraicClosure ℚ) A b D)
    (hrows : ∀ y, y ∈ rationalPart (Submodule.span (AlgebraicClosure ℚ)
      (Set.range (F.columns D))) ↔ ∀ i, (∑ z, MvPolynomial.eval origin (MvPolynomial.pderiv z (eqns i)) * y z) = 0) :
    ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
      structuralRank ℚ (basisLogMatrix A b p x) = effectiveSpaceRank (actual39_kernel_family (actual39_jacobian eqns origin)) ∧
      (basisLogMatrix A b p x).rank = effectiveSpaceRank (actual39_kernel_family (actual39_jacobian eqns origin)) := by
  exact actual39_kernel_ranks refs flux seed A b x (actual39_jacobian eqns origin) F D hD hb hrows
end
end Q484.Main
