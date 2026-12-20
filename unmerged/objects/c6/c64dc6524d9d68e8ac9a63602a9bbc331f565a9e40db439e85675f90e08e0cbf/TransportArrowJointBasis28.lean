import Q484.CrystalFull.TransportArrowJointRead28
import Q484.CrystalFull.TransportCrystalFinite
namespace Q484.Crystal
open Q484.CrystalFull
universe u
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
theorem transportArrowJointBasis28 {R : Type} [CommRing R] {I : Ideal R}
    {g : DividedPowers I} {N q : ℕ} {A B W : WeierstrassCurve.Affine R}
    [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
    (P : TraceFrobAction g N A W q) (Q : TraceFrobAction g N B W q)
    (x y : R × R)
    (z : R × R) (s : A.CoordinateRing × pdInfinityRing A)
    (t : B.CoordinateRing × pdInfinityRing B)
    (hs : P.cover.oneMap P.start P.stop ((traceTransportBasis W).vector z).val -
      ((traceTransportBasis A).vector x).val =
        kahlerTotalD R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) s)
    (ht : Q.cover.oneMap Q.start Q.stop ((traceTransportBasis W).vector z).val -
      ((traceTransportBasis B).vector y).val =
        kahlerTotalD R B.CoordinateRing (pdInfinityRing B) (pdAffineIntersection B) t) :
    transportArrowJointData28 P Q x y := by
  let c := (traceTransportBasis W).vector z
  refine ⟨c,c,c,0,0,by rw [sub_self,map_zero],by rw [sub_self,map_zero],?_,?_⟩
  · exact ((crystalCechBoundary P.cover P.start P.stop (traceTransportBasis W)
      (traceTransportBasis A) z x).mpr ⟨s,hs⟩).symm
  · exact ((crystalCechBoundary Q.cover Q.start Q.stop (traceTransportBasis W)
      (traceTransportBasis B) z y).mpr ⟨t,ht⟩).symm
#print axioms transportArrowJointBasis28
end Q484.Crystal
