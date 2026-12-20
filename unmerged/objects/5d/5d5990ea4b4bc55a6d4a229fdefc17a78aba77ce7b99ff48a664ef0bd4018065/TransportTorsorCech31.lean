import Q484.CrystalFull.TransportArrowJointBoundary28
namespace Q484.Crystal
universe u

theorem transportTorsorCech31 {R : Type u} [CommRing R]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (left right : LinearMap.ker
      (kahlerTotalNext R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)))
    (h : (curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).symm
          (Submodule.Quotient.mk left) =
        (curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).symm
          (Submodule.Quotient.mk right)) :
    ∃ s t : W.CoordinateRing × pdInfinityRing W,
      s = 0 ∧
      left.val - left.val = kahlerTotalD R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) s ∧
      right.val - left.val = kahlerTotalD R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) t := by
  have e := (curveCechForms R W.CoordinateRing (pdInfinityRing W)
    (pdAffineIntersection W)).symm.injective h.symm
  rw [Submodule.Quotient.eq] at e
  obtain ⟨t, ht⟩ := e
  refine ⟨0,t,rfl,by rw [sub_self, map_zero],?_⟩
  exact (congrArg Subtype.val ht).symm

#print axioms transportTorsorCech31
end Q484.Crystal
