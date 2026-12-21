import Q484.Crystal.TraceTransportRelated

namespace Q484.Crystal
variable {R : Type*} [CommRing R] {p r m : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p : R)}) R]
    {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]

theorem transportFrobCommute37 (hv : ¬ IsUnit (p : R))
    (a : TraceFrobRelated p r A A) (w : TraceFrobRelated p r W W)
    (l : TraceFrobRelated p (r * m) A W) :
    w.matrix hv * l.matrix hv = l.matrix hv * a.matrix hv := by
  exact (l.compose w (l.trans w) hv rfl).symm.trans
    (a.compose l (l.trans w) hv (Nat.add_comm _ _))

#print axioms transportFrobCommute37
end Q484.Crystal
