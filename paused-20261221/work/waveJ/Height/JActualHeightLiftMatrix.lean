import Q484.CrystalFull.TransportIntegralLines
import Q484.CrystalFull.TransportLiftLineMarked
namespace Q484.Crystal
open Q484.CrystalFull IsLocalRing WeierstrassCurve
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
variable {F : Type} [Field F] [CharZero F] [DecidableEq F]
    (O : ValuationSubring F) [DecidableEq (ResidueField O)]

theorem actualShortLiftMatrix (L M : IntermediateField ℚ F)
    (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic] (ψ : AddMonoid.End Y.toAffine.Point)
    (V : WeierstrassCurve (integralPart O.toSubring L))
    (v : VariableChange (integralPart O.toSubring L))
    (Q d : (Matrix (Fin 2) (Fin 2) M)ˣ) (line : TransportIntegralLine O L M Y ψ V v Q d) :
  let j := (integralPart O.toSubring L).subtype
  let H := V.map j
  let E := H.map (algebraMap O F)
  let w := (v.map j).map (algebraMap O F)
  (d * Q * d⁻¹).val.map M.val =
    !![(w.u:F),0;0,(↑w.u⁻¹:F)] * Q.val.map M.val *
      !![(↑w.u⁻¹:F),0;0,(w.u:F)] := by
  intro j H E w
  obtain ⟨good,D,hd,a,U,red,f,hD,hY,coord,rep,ns,short,surj,res,iter,diag,diagInv⟩ := line
  let m : Matrix (Fin 2) (Fin 2) M →+* Matrix (Fin 2) (Fin 2) F := M.val.toRingHom.mapMatrix
  change m (d.val * Q.val * d.inv) = _
  rw [map_mul, map_mul]
  change d.val.map M.val * Q.val.map M.val * d.inv.map M.val = _
  rw [diag,diagInv]
end Q484.Crystal
