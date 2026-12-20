import Q484.Crystal.ExceptionNeroSpecialN7IntegralCM
import Q484.Crystal.TraceResidueMap

namespace Q484.Crystal.NeroFirstCopy
open IsLocalRing

theorem realVeluSameReduction23 {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve B)
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    {D D' : WeierstrassCurve (ResidueField B)} [D.IsElliptic] [D'.IsElliptic]
    (he : W.map B.toSubring.subtype = E) (he' : W.map B.toSubring.subtype = E')
    (hd : W.map (residue B) = D) (hd' : W.map (residue B) = D')
    (r : E.toAffine.Point →+ D.toAffine.Point)
    (r' : E'.toAffine.Point →+ D'.toAffine.Point)
    (hr : TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r)
    (hr' : TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E' D' r')
    (P : E.toAffine.Point) :
    specialN7Identify (hd.symm.trans hd') (r P) =
      r' (specialN7Identify (he.symm.trans he') P) := by
  have hE := he.symm.trans he'
  have hD := hd.symm.trans hd'
  cases hE
  cases hD
  exact congrFun (TracePointResidue.unique B.toSubring.subtype (residue B) hr hr') P

#print axioms realVeluSameReduction23
end Q484.Crystal.NeroFirstCopy
