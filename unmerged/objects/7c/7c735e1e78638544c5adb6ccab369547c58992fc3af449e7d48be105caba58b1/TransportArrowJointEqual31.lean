import Q484.CrystalFull.TransportTorsorCech31
namespace Q484.Crystal
universe u
theorem transportArrowJointEqual31 {R : Type u} [CommRing R] {I : Ideal R}
    {g : DividedPowers I} {N q : ℕ} {A B W : WeierstrassCurve.Affine R}
    [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
    (P : TraceFrobAction g N A W q) (Q : TraceFrobAction g N B W q)
    (x y : R × R)
    (left right : LinearMap.ker
      (kahlerTotalNext R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)))
    (h : (curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).symm
          (Submodule.Quotient.mk left) =
        (curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).symm
          (Submodule.Quotient.mk right))
    (hl : (traceTransportBasis A).equiv x = P.cover.homologyMap P.start P.stop
      ((curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).symm
        (Submodule.Quotient.mk left)))
    (hr : (traceTransportBasis B).equiv y = Q.cover.homologyMap Q.start Q.stop
      ((curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).symm
        (Submodule.Quotient.mk right))) :
    transportArrowReadPair20 P Q x y := by
  obtain ⟨s,t,_,hs,ht⟩ := transportTorsorCech31 W left right h
  exact transportArrowJointBoundary28 P Q x y left right left s t hs ht hl hr

#print axioms transportArrowJointEqual31
end Q484.Crystal
