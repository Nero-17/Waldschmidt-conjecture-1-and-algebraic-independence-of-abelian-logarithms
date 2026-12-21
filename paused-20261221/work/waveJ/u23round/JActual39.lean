import Q484.Main.RationalRanks
namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section

theorem actual39_basis_rank (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {m n : ℕ} (A : AbelianVariety ℚ)
    (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin)) (x : (Fin m) → A.points) :
    let B := baseChangeAbelian (AlgebraicClosure ℚ) A
    ∃ (F : FamilyGeometry B (geometricTuple A x)) (D : B.parameters (Fin n)),
      B.goodParameters D ∧ rationalBasisChart (AlgebraicClosure ℚ) A b D ∧
      let V := rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))
      ∃ M : Fin (finrank ℚ V) → Matrix (Fin n) (Fin m) ℚ,
        Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => M i z.1 z.2) = V ∧
        ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
          structuralRank ℚ (basisLogMatrix A b p x) = effectiveSpaceRank M ∧
          (basisLogMatrix A b p x).rank = effectiveSpaceRank M := by
  obtain ⟨F,D,hD,hb,_⟩ := structural_ranks refs flux seed A b x
  let V := rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))
  let basis := Module.finBasis ℚ V
  let M : Fin (finrank ℚ V) → Matrix (Fin n) (Fin m) ℚ :=
    fun i => Matrix.of fun u v => (basis i).val (u,v)
  have hspan : Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => M i z.1 z.2) = V := by
    have heq : (fun i (z : Fin n × Fin m) => M i z.1 z.2) = (V.subtype ∘ basis) := by
      funext i z
      cases z
      rfl
    rw [heq, Set.range_comp, ← Submodule.map_span, basis.span_eq]
    simp
  exact ⟨F,D,hD,hb,M,hspan,effective_ranks refs flux seed A b x M F D hD hb hspan⟩
end
end Q484.Main
