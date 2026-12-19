import Q484.Crystal.ExceptionNeroSpecialN7IntegralCM

namespace Q484.Crystal.NeroFirstCopy

theorem firstSourceRat {L α : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
    [Infinite L] [CharP L 3]
    (spec : α → WeierstrassCurve L) [∀ i, (spec i).IsElliptic]
    (D : WeierstrassCurve L) [D.IsElliptic] (hd : D = ⟨0,0,0,-1,0⟩)
    (ss : ∀ i (P : (spec i).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (i : α) {A : WeierstrassCurve L} [A.IsElliptic] (same : A = spec i) :
    TraceRationalMap ((specialN7Identify same).trans
      (specialN7Pick spec D hd ss i)).toAddMonoidHom ∧
    TraceRationalMap ((specialN7Identify same).trans
      (specialN7Pick spec D hd ss i)).symm.toAddMonoidHom := by
  subst A
  exact specialN7PickRat spec D hd ss i

#print axioms firstSourceRat
end Q484.Crystal.NeroFirstCopy
