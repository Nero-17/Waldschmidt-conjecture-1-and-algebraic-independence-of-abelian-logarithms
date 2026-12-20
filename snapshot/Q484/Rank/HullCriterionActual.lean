import Q484.Rank.RationalPlaces

namespace Q484.Rank
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section

theorem rational_rank_iff_conjugate_bound
    {K I J S : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    {L : Type} [Field L] [CharZero L] [Algebra K L]
    [Fintype I] [Fintype J] [Fintype S]
    (Y : Matrix I J L) (T : S → I × J → K) (x : S → L)
    (hx : AlgebraicIndependent K x)
    (hy : ∀ i j, Y i j = ∑ s, algebraMap K L (T s (i,j)) * x s) :
    let V := Submodule.span K (Set.range T)
    structuralRank ℚ Y = Y.rank ↔
      ∀ v ∈ conjugateSpan V, (Matrix.of fun i j => v (i,j)).rank ≤ matrixSpaceRank K V := by
  intro V
  rw [rational_structuralRank_conjugates K Y T x hx hy,
    (structuralRank_specialization K Y T x hx hy).2, ← matrixSpaceRank_le_iff]
  refine ⟨fun h => h.le, fun h => le_antisymm h ?_⟩
  apply (matrixSpaceRank_le_iff K V _).mpr
  intro v hv
  apply (matrixSpaceRank_le_iff K (conjugateSpan V) _).mp le_rfl v
  exact Submodule.subset_span ⟨1, v, hv, rfl⟩

theorem rational_tuple_conjugate_hull (main : allPlacesAbelianLogarithm)
    {J : Type} [Fintype J] {n : ℕ} (A : AbelianVariety ℚ)
    (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin)) (x : J → A.points) :
    let B := baseChangeAbelian (AlgebraicClosure ℚ) A
    ∃ (F : FamilyGeometry B (geometricTuple A x)) (D : B.parameters (Fin n)),
      B.goodParameters D ∧ rationalBasisChart (AlgebraicClosure ℚ) A b D ∧
      ∀ (p : ℕ) [Fact p.Prime],
      let Y := basisLogMatrix A b p x
      let V := Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D))
      conjugateSpan V = V ∧ structuralRank ℚ Y = Y.rank ∧
        Y.rank = matrixSpaceRank (AlgebraicClosure ℚ) V := by
  intro B
  obtain ⟨D,hD,hb,he⟩ := geometric_chart_entry (AlgebraicClosure ℚ) A b
  obtain ⟨F⟩ := family_geometry B (geometricTuple A x)
  refine ⟨F,D,hD,hb,?_⟩
  intro p hp Y V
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
  obtain ⟨hr,hm,_⟩ := rational_of_all_embeddings Y (F.columns D) h
  refine ⟨?_,hr,hm⟩
  let z := fun ij : Fin n × J => algebraMap ℚ_[p] ℂ_[p] (Y ij.1 ij.2)
  apply conjugateSpan_of_embeddingHull z V
  intro e
  letI := e.toAlgebra
  obtain ⟨u,hu,heq⟩ := h e
  exact matrixHull_eq_span (AlgebraicClosure ℚ) z u (F.columns D)
    hu.linearIndependent (fun ij => heq ij.1 ij.2)

end
end Q484.Rank
