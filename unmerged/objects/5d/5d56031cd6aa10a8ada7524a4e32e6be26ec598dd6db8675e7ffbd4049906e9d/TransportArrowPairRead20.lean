import Q484.CrystalFull.TransportArrowMergeGridChange20
import Q484.CrystalFull.TransportArrowPair20
namespace Q484.Crystal
universe u
set_option maxHeartbeats 2600000

theorem transportArrowPairRead20 {R : Type u} [CommRing R] {I : Ideal R}
    {g : DividedPowers I} {N q : ℕ} {A B W : WeierstrassCurve.Affine R}
    [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
    (P : TraceFrobAction g N A W q) (Q : TraceFrobAction g N B W q)
    (x y : R × R)
    (left right : LinearMap.ker
      (kahlerTotalNext R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)))
    (same : Submodule.Quotient.mk (p := cechBoundaries
      (kahlerTotalD R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)) _
      (kahlerTotalSquare R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W))) left =
        Submodule.Quotient.mk right)
    (hl : (traceTransportBasis A).equiv x = P.cover.homologyMap P.start P.stop
      ((curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).symm
        (Submodule.Quotient.mk left)))
    (hr : (traceTransportBasis B).equiv y = Q.cover.homologyMap Q.start Q.stop
      ((curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).symm
        (Submodule.Quotient.mk right))) :
    ∃ v, x = P.coords v ∧ y = Q.coords v := by
  let E := 
    (curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W))
  refine ⟨(traceTransportBasis W).equiv.symm (E.symm (Submodule.Quotient.mk left)),?_,?_⟩
  · apply (traceTransportBasis A).equiv.injective
    simp only [TraceFrobAction.coords,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    exact hl
  · rw [same]
    apply (traceTransportBasis B).equiv.injective
    simp only [TraceFrobAction.coords,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    exact hr
#print axioms transportArrowPairRead20
end Q484.Crystal
