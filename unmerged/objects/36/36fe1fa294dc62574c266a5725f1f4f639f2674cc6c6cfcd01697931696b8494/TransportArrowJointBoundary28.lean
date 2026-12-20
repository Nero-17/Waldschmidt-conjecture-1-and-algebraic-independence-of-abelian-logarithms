import Q484.CrystalFull.TransportArrowReadEvent20
namespace Q484.Crystal
universe u
theorem transportArrowJointBoundary28 {R : Type u} [CommRing R] {I : Ideal R}
    {g : DividedPowers I} {N q : ℕ} {A B W : WeierstrassCurve.Affine R}
    [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
    (P : TraceFrobAction g N A W q) (Q : TraceFrobAction g N B W q)
    (x y : R × R)
    (left right : LinearMap.ker
      (kahlerTotalNext R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)))
    (middle : LinearMap.ker
      (kahlerTotalNext R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)))
    (s t : W.CoordinateRing × pdInfinityRing W)
    (hs : left.val - middle.val = kahlerTotalD R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) s)
    (ht : right.val - middle.val = kahlerTotalD R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) t)
    (hl : (traceTransportBasis A).equiv x = P.cover.homologyMap P.start P.stop
      ((curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).symm
        (Submodule.Quotient.mk left)))
    (hr : (traceTransportBasis B).equiv y = Q.cover.homologyMap Q.start Q.stop
      ((curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).symm
        (Submodule.Quotient.mk right))) :
    transportArrowReadPair20 P Q x y := by
  refine ⟨left,right,?_,hl,hr⟩
  rw [Submodule.Quotient.eq]
  refine ⟨s-t,Subtype.ext ?_⟩
  change kahlerTotalD R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) (s-t) =
    left.val - right.val
  rw [map_sub, ← hs, ← ht]
  abel

#print axioms transportArrowJointBoundary28
end Q484.Crystal
