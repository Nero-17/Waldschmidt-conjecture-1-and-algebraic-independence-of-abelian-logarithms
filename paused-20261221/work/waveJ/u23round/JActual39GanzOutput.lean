import JActual39SameTuple
import JActual39Generators
import JActual39Encode
namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj

set_option maxHeartbeats 2400000 in
theorem actual39_ganz_output (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {n m : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) :
    let B := baseChangeAbelian (AlgebraicClosure ℚ) A
    ∃ (F : FamilyGeometry B (geometricTuple A x)) (D : B.parameters (Fin n)),
      B.goodParameters D ∧ rationalBasisChart (AlgebraicClosure ℚ) A b D ∧
      let V := rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))
      ∀ {s : ℕ} (M : Fin s → Matrix (Fin n) (Fin m) ℚ),
        Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => M i z.1 z.2) = V →
        ∃ e : Fin s → Fin n → Fin m → ℤ × ℕ,
          (∀ i u v, 0 < (e i u v).2) ∧ actual39_decode_matrix e = M ∧
          effectiveSpaceRank (actual39_decode_matrix e) = actual39_generic_rank M ∧
          actual39_generic_rank M = matrixSpaceRank ℚ V ∧
          ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
            structuralRank ℚ (basisLogMatrix A b p x) = actual39_generic_rank M ∧
            (basisLogMatrix A b p x).rank = actual39_generic_rank M := by
  intro B
  obtain ⟨F,D,hD,hb,_,hall⟩ := actual39_same_tuple refs flux seed A b x
  refine ⟨F,D,hD,hb,?_⟩
  intro V s M hM
  obtain ⟨e,hpos,he,_⟩ := actual39_decode M
  have hdec : actual39_decode_matrix e = M := he
  have hr : actual39_generic_rank M = matrixSpaceRank ℚ V := by
    rw [← actual39_generic_grid, effectiveSpaceRank_eq, hM]
  refine ⟨e,hpos,hdec,by rw [hdec,actual39_generic_grid],hr,?_⟩
  let q := Module.finBasis ℚ V
  intro p hp
  rw [hr, ← actual39_ganz_basis q]
  exact (hall q).2 p
end Q484.Main
