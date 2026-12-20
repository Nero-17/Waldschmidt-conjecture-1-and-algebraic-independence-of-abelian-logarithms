import Q484.CrystalFull.TransportVerticalModel
import Q484.CrystalFull.TransportActualFiber
namespace Q484.Crystal
open IsLocalRing

theorem transport_shift_target_match {O K : Type*} [CommRing O] [IsLocalRing O]
    [NormedField K] [IsUltrametricDist K]
    (α : O →+* traceTransportBall K) [IsLocalHom α]
    (H Y : WeierstrassCurve O) (c : O) (same : Y.map (residue O) = H.map (residue O)) :
    ((transportVertical c • Y).map α).map (residue _) =
      ((transportVertical c • H).map α).map (residue _) := by
  have comp : (residue (traceTransportBall K)).comp α = (ResidueField.map α).comp (residue O) :=
    RingHom.ext fun x => (ResidueField.map_residue α x).symm
  rw [WeierstrassCurve.map_map,WeierstrassCurve.map_map,comp,← WeierstrassCurve.map_map,
    ← WeierstrassCurve.map_map,(transport_vertical_pair_model Y H c (residue O) same).1]
#print axioms transport_shift_target_match
end Q484.Crystal
