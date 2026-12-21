import JActual39Descent
namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section

theorem actual39_descent_ranks (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {n : ℕ}
    {m s : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points)
    (F : FamilyGeometry (baseChangeAbelian (AlgebraicClosure ℚ) A) (geometricTuple A x))
    (D : (baseChangeAbelian (AlgebraicClosure ℚ) A).parameters (Fin n))
    (hD : (baseChangeAbelian (AlgebraicClosure ℚ) A).goodParameters D)
    (hb : rationalBasisChart (AlgebraicClosure ℚ) A b D)
    (P : Matrix (Fin n × Fin m) (Fin s) ℚ)
    (C : Matrix (Fin s) (Fin F.d) (AlgebraicClosure ℚ))
    (B : Matrix (Fin F.d) (Fin s) (AlgebraicClosure ℚ))
    (hf : ∀ j z, F.columns D j z = ∑ i, C i j * algebraMap ℚ (AlgebraicClosure ℚ) (P z i))
    (hp : ∀ i z, algebraMap ℚ (AlgebraicClosure ℚ) (P z i) = ∑ j, B j i * F.columns D j z) :
    let M := fun j => Matrix.of fun i l => P (i,l) j
    ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
      structuralRank ℚ (basisLogMatrix A b p x) = effectiveSpaceRank M ∧
      (basisLogMatrix A b p x).rank = effectiveSpaceRank M := by
  intro M
  apply effective_ranks refs flux seed A b x M F D hD hb
  refine actual39_descent (F.columns D) (fun i z => P z i) ?_ ?_
  · intro j
    have he : F.columns D j = ∑ i, C i j • (fun z => algebraMap ℚ (AlgebraicClosure ℚ) (P z i)) := by
      funext z
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hf j z
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · intro i
    have he : (fun z => algebraMap ℚ (AlgebraicClosure ℚ) (P z i)) = ∑ j, B j i • F.columns D j := by
      funext z
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hp i z
    rw [he]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
end
end Q484.Main
