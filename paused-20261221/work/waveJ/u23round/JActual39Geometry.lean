import JActual39Coordinates
namespace Q484.Rank
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
variable {J : Type} [Fintype J] {n : ℕ}

theorem actual39_geometric_coordinates (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : J → A.points) (p : ℕ) [Fact p.Prime] :
    let B := baseChangeAbelian (AlgebraicClosure ℚ) A
    ∃ (F : FamilyGeometry B (geometricTuple A x)) (D : B.parameters (Fin n)),
      B.goodParameters D ∧ rationalBasisChart (AlgebraicClosure ℚ) A b D ∧
      ∃ (s : ℕ) (P : Matrix (Fin n × J) (Fin s) ℚ)
        (C : Matrix (Fin s) (Fin F.d) (AlgebraicClosure ℚ))
        (T : Matrix (Fin F.d) (Fin s) (AlgebraicClosure ℚ)),
      (∀ j z, F.columns D j z = ∑ i, C i j * algebraMap ℚ (AlgebraicClosure ℚ) (P z i)) ∧
      (∀ i z, algebraMap ℚ (AlgebraicClosure ℚ) (P z i) = ∑ j, T j i * F.columns D j z) := by
  intro B
  obtain ⟨D,hD,hb,he⟩ := geometric_chart_entry (AlgebraicClosure ℚ) A b
  obtain ⟨F⟩ := family_geometry B (geometricTuple A x)
  refine ⟨F,D,hD,hb,?_⟩
  let Y := basisLogMatrix A b p x
  let V := Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D))
  letI := complexPadicAlgebra p
  have h : ∀ e : AlgebraicClosure ℚ →+* ℂ_[p], ∃ u : Fin F.d → ℂ_[p],
      (letI := e.toAlgebra; AlgebraicIndependent (AlgebraicClosure ℚ) u) ∧
      ∀ i j, algebraMap ℚ_[p] ℂ_[p] (Y i j) =
        ∑ s, e (F.columns D s (i,j)) * u s := by
    intro e
    letI := e.toAlgebra
    obtain ⟨log,hl,_⟩ := main (AlgebraicClosure ℚ) p ℂ_[p] (complexPadic_dense p) B n D hD
    obtain ⟨u,hu,hg⟩ := F.generic main p (complexPadic_dense p) D hD log hl
    exact ⟨u,hu,fun i j => (he p ℂ_[p] log hl (x j) i).symm.trans (hg i j)⟩
  let z := fun ij : Fin n × J => algebraMap ℚ_[p] ℂ_[p] (Y ij.1 ij.2)
  have hv : ∀ e : AlgebraicClosure ℚ →+* ℂ_[p],
      (letI := e.toAlgebra; matrixHull (AlgebraicClosure ℚ) z) = V := by
    intro e
    letI := e.toAlgebra
    obtain ⟨u,hu,heq⟩ := h e
    exact matrixHull_eq_span (AlgebraicClosure ℚ) z u (F.columns D)
      hu.linearIndependent (fun ij => heq ij.1 ij.2)
  let W := matrixHull ℚ z
  let q := Module.finBasis ℚ W
  obtain ⟨C,T,hC,hT⟩ := actual39_coordinates (F.columns D) W q (rational_of_embeddingHull z V hv)
  exact ⟨_,Matrix.of (fun z i => (q i).val z),C,T,hC,hT⟩
end
end Q484.Rank
