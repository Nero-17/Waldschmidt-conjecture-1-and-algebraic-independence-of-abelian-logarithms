import JActual39GanzOutput
import JActual39GridWitness
namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 2400000 in
theorem actual39_rational_grid (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {n m : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) :
    let B := baseChangeAbelian (AlgebraicClosure ℚ) A
    ∃ (F : FamilyGeometry B (geometricTuple A x)) (D : B.parameters (Fin n)),
      B.goodParameters D ∧ rationalBasisChart (AlgebraicClosure ℚ) A b D ∧
      let V := rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))
      ∃ (s : ℕ) (e : Fin s → Fin n → Fin m → ℤ × ℕ)
        (c : Fin s → Fin (min n m + 1)),
        let M := actual39_decode_matrix e
        let Y := ∑ i, ((c i).val : ℚ) • M i
        (∀ i u v, 0 < (e i u v).2) ∧
        Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => M i z.1 z.2) = V ∧
        (fun z : Fin n × Fin m => Y z.1 z.2) ∈ V ∧
        Y.rank = actual39_generic_rank M ∧ Y.rank = matrixSpaceRank ℚ V ∧
        ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
          structuralRank ℚ (basisLogMatrix A b p x) = Y.rank ∧
          (basisLogMatrix A b p x).rank = Y.rank := by
  intro B
  obtain ⟨F,D,hD,hb,hout⟩ := actual39_ganz_output refs flux seed A b x
  refine ⟨F,D,hD,hb,?_⟩
  intro V
  let q := Module.finBasis ℚ V
  obtain ⟨e,hpos,hdec,heff,hr,hp⟩ := hout (ganzFamily q) (ganzFamily_span q)
  obtain ⟨c,hc,_,_⟩ := actual39_grid_witness (actual39_decode_matrix e)
  refine ⟨_,e,c,?_⟩
  intro M Y
  have hs : Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => M i z.1 z.2) = V := by
    unfold M
    rw [hdec]
    exact ganzFamily_span q
  have hy : Y.rank = actual39_generic_rank (ganzFamily q) := hc.trans heff
  refine ⟨hpos,hs,?_,hc.trans (actual39_generic_grid M),hy.trans hr,?_⟩
  · have he : (fun z : Fin n × Fin m => Y z.1 z.2) =
        ∑ i, ((c i).val : ℚ) • (fun z : Fin n × Fin m => M i z.1 z.2) := by
      funext z
      simp only [Y, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply]
    rw [he]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact (Submodule.span_le.mp hs.le) ⟨i,rfl⟩
  · rw [hy]
    exact hp
end Q484.Main
