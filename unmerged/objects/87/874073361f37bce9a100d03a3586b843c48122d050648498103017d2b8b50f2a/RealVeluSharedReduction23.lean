import Q484.Crystal.RealVeluSameReduction23

namespace Q484.Crystal.NeroFirstCopy
open IsLocalRing

theorem realVeluSharedReduction23 {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve B) [W.IsElliptic]
    {E : WeierstrassCurve K} [E.IsElliptic]
    (he : W.map B.toSubring.subtype = E)
    {Y : WeierstrassCurve (ResidueField B)} [Y.IsElliptic]
    (f : (W.map (residue B)).toAffine.Point ≃+ Y.toAffine.Point)
    (a : AddMonoid.End (W.map B.toSubring.subtype).toAffine.Point)
    (β : AddMonoid.End Y.toAffine.Point)
    (r : (W.map B.toSubring.subtype).toAffine.Point →+ (W.map (residue B)).toAffine.Point)
    (r' : E.toAffine.Point →+ (W.map (residue B)).toAffine.Point)
    (hr : TracePointResidue (B := ↥B) B.toSubring.subtype (residue B)
      (W.map B.toSubring.subtype) (W.map (residue B)) r)
    (hr' : TracePointResidue (B := ↥B) B.toSubring.subtype (residue B)
      E (W.map (residue B)) r')
    (act : ∀ x, f (r (a x)) = β (f (r x))) :
    (∀ x, r' (specialN7Identify he x) = r x) ∧
    (∀ y, f (r' (specialN7Identify he (a ((specialN7Identify he).symm y)))) =
      β (f (r' y))) := by
  have same (x : (W.map B.toSubring.subtype).toAffine.Point) :
      r' (specialN7Identify he x) = r x :=
    (realVeluSameReduction23 B W rfl he rfl rfl r r' hr hr' x).symm
  refine ⟨same,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := (specialN7Identify he).surjective y
  rw [AddEquiv.symm_apply_apply, same, same, act]

#print axioms realVeluSharedReduction23
end Q484.Crystal.NeroFirstCopy
