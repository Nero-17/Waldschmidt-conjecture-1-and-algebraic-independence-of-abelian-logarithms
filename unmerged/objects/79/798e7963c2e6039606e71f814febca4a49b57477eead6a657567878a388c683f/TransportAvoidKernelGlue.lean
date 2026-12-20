import Q484.CrystalFull.TransportAvoidKernelMaps
namespace Q484.Crystal
universe u
variable {B L R H Z : Type u} [CommRing B] [CommRing L] [CommRing R] [CommRing H]
  [CommRing Z] [Algebra B L] [Algebra B R] [Algebra B H] [Algebra L H] [Algebra R H]
set_option maxHeartbeats 2000000
theorem transport_vertical_glue (D : WeierstrassCurve.Affine B)
    [Algebra D.CoordinateRing H] [Algebra (pdInfinityRing D) H]
    [Algebra D.CoordinateRing L] [Algebra (pdInfinityRing D) R]
    [Algebra (pdAffineIntersection D) H]
    [IsScalarTower D.CoordinateRing L H] [IsScalarTower (pdInfinityRing D) R H]
    [IsScalarTower D.CoordinateRing (pdAffineIntersection D) H]
    [IsScalarTower (pdInfinityRing D) (pdAffineIntersection D) H]
    (l : D.CoordinateRing →ₐ[B] L) (r : pdInfinityRing D →ₐ[B] R)
    (h : pdAffineIntersection D →ₐ[B] H)
    (hl : ∀ x, h (algebraMap D.CoordinateRing (pdAffineIntersection D) x) = algebraMap L H (l x))
    (hr : ∀ x, h (traceTransportOverlapMap D x) = algebraMap R H (r x))
    (a : H →+* Z) :
    let u := a.comp (algebraMap L H)
    let v := a.comp (algebraMap R H)
    v (algebraMap (pdInfinityRing D) R (traceFrobT D)) =
      u (algebraMap D.CoordinateRing L (traceFrobX D)) * v (algebraMap (pdInfinityRing D) R (traceFrobZ D)) ∧
    u (algebraMap D.CoordinateRing L (traceFrobY D)) * v (algebraMap (pdInfinityRing D) R (traceFrobZ D)) = 1 ∧
    v (r (traceFrobT D)) = u (l (traceFrobX D)) * v (r (traceFrobZ D)) ∧
    u (l (traceFrobY D)) * v (r (traceFrobZ D)) = 1 := by
  intro u v
  have ht : algebraMap (pdInfinityRing D) (pdAffineIntersection D) (traceFrobT D) =
      algebraMap D.CoordinateRing (pdAffineIntersection D) (traceFrobX D) *
      algebraMap (pdInfinityRing D) (pdAffineIntersection D) (traceFrobZ D) :=
    (pdOverlapIso_coordinates D).2.2.1
  have hz : algebraMap D.CoordinateRing (pdAffineIntersection D) (traceFrobY D) *
      algebraMap (pdInfinityRing D) (pdAffineIntersection D) (traceFrobZ D) = 1 :=
    (pdOverlapIso_coordinates D).2.2.2
  have e (x) : h (algebraMap (pdInfinityRing D) (pdAffineIntersection D) x) = algebraMap R H (r x) := hr x
  have t := congrArg h ht
  have z := congrArg h hz
  rw [map_mul,hl,e,e] at t
  rw [map_mul,hl,e,map_one] at z
  have s := congrArg (algebraMap (pdAffineIntersection D) H) ht
  have w := congrArg (algebraMap (pdAffineIntersection D) H) hz
  rw [map_mul,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply] at s
  rw [map_mul,map_one,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply] at w
  simp only [u,v,RingHom.comp_apply,← IsScalarTower.algebraMap_apply D.CoordinateRing L H,
    ← IsScalarTower.algebraMap_apply (pdInfinityRing D) R H,← map_mul,s,w,t,z,map_one,and_self]
#print axioms transport_vertical_glue
end Q484.Crystal
