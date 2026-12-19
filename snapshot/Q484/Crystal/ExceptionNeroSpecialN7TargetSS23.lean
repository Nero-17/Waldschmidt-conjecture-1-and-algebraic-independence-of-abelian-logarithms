import Q484.Crystal.ExceptionNeroFirstSourceRat

namespace Q484.Crystal.NeroFirstCopy

theorem specialN7TargetSS23 {L : Type} [Field L] [DecidableEq L]
    {S T U : WeierstrassCurve L} [S.IsElliptic] [T.IsElliptic] [U.IsElliptic]
    (src : S.toAffine.Point ≃+ U.toAffine.Point)
    (b : T.toAffine.Point ≃+ U.toAffine.Point)
    (ss : ∀ P : S.toAffine.Point, (3 : ℕ) • P = 0 → P = 0) :
    ∀ P : T.toAffine.Point, (3 : ℕ) • P = 0 → P = 0 := by
  intro P h
  let e := b.trans src.symm
  apply e.injective
  rw [map_zero]
  apply ss
  rw [← map_nsmul, h, map_zero]

theorem specialN7TargetPickRat23 {L α : Type} [Field L] [DecidableEq L]
    [IsAlgClosed L] [Infinite L] [CharP L 3]
    (S U : WeierstrassCurve L) [S.IsElliptic] [U.IsElliptic]
    (hu : U = ⟨0,0,0,-1,0⟩)
    (T : α → WeierstrassCurve L) [∀ i, (T i).IsElliptic]
    (src : S.toAffine.Point ≃+ U.toAffine.Point)
    (b : ∀ i, (T i).toAffine.Point ≃+ U.toAffine.Point)
    (ss : ∀ P : S.toAffine.Point, (3 : ℕ) • P = 0 → P = 0) :
    ∃ ht : ∀ i (P : (T i).toAffine.Point), (3 : ℕ) • P = 0 → P = 0,
      ∀ i, TraceRationalMap (specialN7Pick T U hu ht i).toAddMonoidHom ∧
        TraceRationalMap (specialN7Pick T U hu ht i).symm.toAddMonoidHom := by
  have ht := fun i => specialN7TargetSS23 (S := S) (T := T i) (U := U) src (b i) ss
  exact ⟨ht, fun i => specialN7PickRat T U hu ht i⟩

#print axioms specialN7TargetSS23
#print axioms specialN7TargetPickRat23
end Q484.Crystal.NeroFirstCopy
