import Q484.CrystalFull.TransportActualFiber

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing WeierstrassCurve

theorem entry75LineReduction {K F : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Field F] (O : ValuationSubring F)
    (α : O →+* traceTransportBall K) [IsLocalHom α]
    (H : WeierstrassCurve O) (v : VariableChange O)
    (D Y : WeierstrassCurve (ResidueField O))
    (hd : H.map (residue O) = D) (hv : v.map (residue O) • D = Y)
    (W : WeierstrassCurve O) (hw : W.map (residue O) = Y) :
    (W.map α).map (residue _) = ((v • H).map α).map (residue _) := by
  have he : (residue (traceTransportBall K)).comp α = (ResidueField.map α).comp (residue O) :=
    RingHom.ext fun x => (ResidueField.map_residue α x).symm
  have hv' : (v • H).map (residue O) = Y := by
    rw [← WeierstrassCurve.map_variableChange, hd, hv]
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map, he,
    ← WeierstrassCurve.map_map, ← WeierstrassCurve.map_map (v • H), hw, hv']

#print axioms entry75LineReduction
end Q484.JointCrystal
