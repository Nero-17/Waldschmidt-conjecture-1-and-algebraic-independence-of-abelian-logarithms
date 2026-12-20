import Q484.Rank.StructuralAllPlaces
namespace Q484.Rank
open Q484.Geometry Q484.Spread Module
open scoped Classical
noncomputable section

theorem rationalClosureAcrossPrimes (main : allPlacesAbelianLogarithm)
    {J : Type} [Fintype J] {n : ℕ} (A : AbelianVariety ℚ)
    (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin)) (x : J → A.points)
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    basisDimension A b p ∧ basisDimension A b q ∧
    (basisLogMatrix A b p x).rank = structuralRank ℚ (basisLogMatrix A b q x) ∧
    (basisLogMatrix A b p x).rank = (basisLogMatrix A b q x).rank ∧
    matrixHull ℚ (fun ij : Fin n × J => basisLogMatrix A b p x ij.1 ij.2) =
      matrixHull ℚ (fun ij : Fin n × J => basisLogMatrix A b q x ij.1 ij.2) := by
  obtain ⟨F,D,hD,hb,r,hmax,h⟩ := structural_all_places main A b x
  obtain ⟨dp,hp,_,rp⟩ := h p
  obtain ⟨dq,hq,sq,rq⟩ := h q
  exact ⟨dp,dq,rp.trans sq.symm,rp.trans rq.symm,hp.trans hq.symm⟩
end
end Q484.Rank
