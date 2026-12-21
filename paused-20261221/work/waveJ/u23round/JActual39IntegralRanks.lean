import JActual39Common
namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section

theorem actual39_integral_ranks (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {n : ℕ}
    {m s : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) (M : Fin s → Matrix (Fin n) (Fin m) ℚ)
    (F : FamilyGeometry (baseChangeAbelian (AlgebraicClosure ℚ) A) (geometricTuple A x))
    (D : (baseChangeAbelian (AlgebraicClosure ℚ) A).parameters (Fin n))
    (hD : (baseChangeAbelian (AlgebraicClosure ℚ) A).goodParameters D)
    (hb : rationalBasisChart (AlgebraicClosure ℚ) A b D)
    (hmem : ∀ i, (fun z : Fin n × Fin m => M i z.1 z.2) ∈
      rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D))))
    (hgen : ∀ y ∈ rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D))),
       ∃ c : Fin s → ℚ, ∀ z : Fin n × Fin m,
         y z = ∑ i, c i * M i z.1 z.2) :
    ∃ Z : Fin s → Matrix (Fin n) (Fin m) ℤ,
      ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
      structuralRank ℚ (basisLogMatrix A b p x) = effectiveSpaceRank (fun i => Matrix.of fun u v => (Z i u v : ℚ)) ∧
      (basisLogMatrix A b p x).rank = effectiveSpaceRank (fun i => Matrix.of fun u v => (Z i u v : ℚ)) := by
  obtain ⟨d,hd,Z,_,hspan⟩ := actual39_common_span M
  refine ⟨Z,?_⟩
  apply effective_ranks refs flux seed A b x (fun i => Matrix.of fun u v => (Z i u v : ℚ)) F D hD hb
  change Submodule.span ℚ (Set.range (fun i (z : Fin n × Fin m) => (Z i z.1 z.2 : ℚ))) = _
  rw [hspan]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hmem i
  · intro y hy
    obtain ⟨c,hc⟩ := hgen y hy
    have heq : y = ∑ i, c i •
        (fun z : Fin n × Fin m => M i z.1 z.2) := by
      funext z
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc z
    rw [heq]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨i,rfl⟩

end
end Q484.Main
