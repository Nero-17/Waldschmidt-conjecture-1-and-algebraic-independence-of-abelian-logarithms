import Q484.HeightFull.BoundedField
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Division IntermediateField

theorem rankStopUnique {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    [CharZero L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    {G B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
    {N : ℕ} {R : schemePoints G (Over.mk (𝟙 (Spec (.of K))))}
    {D F F' : IntermediateField K L}
    (h : IsColumnComposite G B N R D F) (h' : IsColumnComposite G B N R D F') :
    F = F' := by
  obtain ⟨q,hq,_,_,rfl⟩ := h
  obtain ⟨q',hq',_,_,rfl⟩ := h'
  have : Normal K L := normal_iff.mpr fun z =>
    ⟨(Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral, IsAlgClosed.splits _⟩
  letI : IsGalois K L := ⟨⟩
  have a := column_minimal_isLeast K L G B N q
  have b := column_minimal_isLeast K L G B N q'
  rw [hq] at a
  rw [hq'] at b
  exact congrArg (fun M => normalClosure K D L ⊔ M) (a.unique b)

#print axioms rankStopUnique
end Q484.Height
