import JActual39Certificate
namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section

theorem actual39_certified_ranks (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {n : ℕ}
    {m r s : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) (E : Matrix (Fin r) (Fin n × Fin m) ℚ)
    (F : FamilyGeometry (baseChangeAbelian (AlgebraicClosure ℚ) A) (geometricTuple A x))
    (D : (baseChangeAbelian (AlgebraicClosure ℚ) A).parameters (Fin n))
    (hD : (baseChangeAbelian (AlgebraicClosure ℚ) A).goodParameters D)
    (hb : rationalBasisChart (AlgebraicClosure ℚ) A b D)
    (P : Matrix (Fin n × Fin m) (Fin s) ℚ)
    (L : Matrix (Fin s) (Fin n × Fin m) ℚ)
    (T : Matrix (Fin n × Fin m) (Fin r) ℚ)
    (hEP : E * P = 0) (hPL : P * L + T * E = 1)
    (hcol : ∀ j, (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).mulVec (F.columns D j) = 0)
    (hdim : Module.finrank (AlgebraicClosure ℚ)
      (LinearMap.ker (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).mulVecLin) ≤
      Module.finrank (AlgebraicClosure ℚ)
        (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))) :
    let M := fun j => Matrix.of fun i l => P (i,l) j
    ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
      structuralRank ℚ (basisLogMatrix A b p x) = effectiveSpaceRank M ∧
      (basisLogMatrix A b p x).rank = effectiveSpaceRank M := by
  intro M
  apply effective_ranks refs flux seed A b x M F D hD hb
  refine (actual39_certified_span E P L T hEP hPL).trans ?_
  symm
  refine actual39_rational_kernel _ E ?_ hdim
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact LinearMap.mem_ker.mpr (hcol j)
end
end Q484.Main
