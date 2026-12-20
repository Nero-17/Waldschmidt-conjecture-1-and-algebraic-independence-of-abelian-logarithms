import Q484.CrystalFull.TransportIntegralLines
namespace Q484.Crystal
open Q484.CrystalFull IsLocalRing WeierstrassCurve
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
theorem TransportIntegralLine.reduction
    {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {O : ValuationSubring F} [DecidableEq (ResidueField O)]
    {L M : IntermediateField ℚ F}
    {Y : WeierstrassCurve (ResidueField O)} [Y.IsElliptic] {ψ : AddMonoid.End Y.toAffine.Point}
    {V : WeierstrassCurve (integralPart O.toSubring L)}
    {v : VariableChange (integralPart O.toSubring L)}
    {Q d : (Matrix (Fin 2) (Fin 2) M)ˣ}
    (h : TransportIntegralLine O L M Y ψ V v Q d)
    {S : Type*} [CommRing S] [IsLocalRing S] (α : O →+* S) [IsLocalHom α] :
    let j := (integralPart O.toSubring L).subtype
    let H := v.map j • V.map j
    (H.map α).map (residue S) = Y.map (ResidueField.map α) ∧ (H.map α).IsElliptic ∧ H.IsElliptic := by
  intro j H
  obtain ⟨good,D,hd,a,U,red,f,e,hv,_⟩ := h
  letI := good
  have he : H.map (residue O) = Y := by
    change (v.map j • V.map j).map (residue O) = Y
    rw [← WeierstrassCurve.map_variableChange,e]
    exact hv
  refine ⟨?_,by unfold H; infer_instance,by unfold H; infer_instance⟩
  rw [← he,WeierstrassCurve.map_map,WeierstrassCurve.map_map]
  congr 1
  exact RingHom.ext fun x => rfl
#print axioms TransportIntegralLine.reduction
end Q484.Crystal
