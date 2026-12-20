import Q484.CrystalFull.TransportAvoidKernelRestrict
import Q484.Crystal.TraceTransportActionOverlap
namespace Q484.Crystal
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency true
theorem transport_vertical_maps (W : WeierstrassCurve.Affine k)
    (R C : Subalgebra k K) (i : W.CoordinateRing ≃ₐ[k] R) (j : pdInfinityRing W ≃ₐ[k] C)
    (f : pdAffineIntersection W →ₐ[k] K)
    (af : ∀ a, f (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = (i a).val)
    (bf : ∀ a, f (algebraMap (pdInfinityRing W) (pdAffineIntersection W) a) = (j a).val)
    (pull : K →ₐ[k] K) (b : pdInfinityRing W) (c d : W.CoordinateRing)
    (nb : (j b).val ≠ 0) (nc : (i c).val ≠ 0) (nd : (i d).val ≠ 0)
    (hr : R ≤ (transportOpen R (i d).val).comap pull)
    (hs : C ≤ (transportOpen C (j b).val).comap pull)
   {V JW U S : Type u} [CommRing V] [CommRing JW] [CommRing U] [CommRing S]
   [Algebra k V] [Algebra k JW] [Algebra k U] [Algebra k S]
   [Algebra W.CoordinateRing JW] [Algebra (pdInfinityRing W) JW] [Algebra V JW]
   [Algebra (pdAffineIntersection W) JW] [Algebra (pdInfinityRing W) V]
   [IsScalarTower k (pdAffineIntersection W) JW] [IsScalarTower k (pdInfinityRing W) V]
   [IsScalarTower W.CoordinateRing (pdAffineIntersection W) JW]
   [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) JW] [IsScalarTower (pdInfinityRing W) V JW]
   [Algebra V S] [Algebra W.CoordinateRing S] [Algebra U S] [Algebra JW S] [Algebra W.CoordinateRing U]
   [IsScalarTower k V S] [IsScalarTower k W.CoordinateRing S] [IsScalarTower k U S]
   [IsScalarTower k JW S] [IsScalarTower k W.CoordinateRing U]
   [IsScalarTower V JW S] [IsScalarTower W.CoordinateRing JW S] [IsScalarTower W.CoordinateRing U S]
   [IsLocalization.Away b V] [IsLocalization.Away d U] [IsLocalization.Away (c*d) S] :
    ∃ (wl : W.CoordinateRing →ₐ[k] U) (wr : pdInfinityRing W →ₐ[k] V)
      (wh : pdAffineIntersection W →ₐ[k] S),
      (∀ x, wh (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap U S (wl x)) ∧
      (∀ x, wh (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = algebraMap V S (wr x)) ∧
      ∃ G : S →ₐ[k] K, Function.Injective G ∧
        (∀ x, G (algebraMap W.CoordinateRing S x) = (i x).val) ∧ ∀ x, G (wh x) = pull (f x) := by
  obtain ⟨F,l,_,el,hl⟩ := transport_vertical_restrict (X:=U) R i d nd pull hr
  obtain ⟨H,r,_,er,hr'⟩ := transport_vertical_restrict (X:=V) C j b nb pull hs
  obtain ⟨G,hG,eg,_⟩ := transport_vertical_local (X:=S) R i (c*d)
    (by rw [map_mul,Subalgebra.coe_mul]; exact mul_ne_zero nc nd)
  let a := IsScalarTower.toAlgHom k U S
  let z := IsScalarTower.toAlgHom k V S
  let t := (IsScalarTower.toAlgHom k JW S).comp (IsScalarTower.toAlgHom k (pdAffineIntersection W) JW)
  have gt : G.comp t = f := by
    apply transport_vertical_ext (traceFrobY W)
    intro x
    change G (algebraMap JW S (algebraMap (pdAffineIntersection W) JW
      (algebraMap W.CoordinateRing (pdAffineIntersection W) x))) = _
    rw [← IsScalarTower.algebraMap_apply W.CoordinateRing (pdAffineIntersection W) JW,← IsScalarTower.algebraMap_apply W.CoordinateRing JW S,eg,af]
  have ga : G.comp a = F := by
    apply transport_vertical_ext d
    intro x
    change G (algebraMap U S (algebraMap W.CoordinateRing U x)) = _
    rw [← IsScalarTower.algebraMap_apply,eg,el]
  have gz : G.comp z = H := by
    apply transport_vertical_ext b
    intro x
    change G (algebraMap V S (algebraMap (pdInfinityRing W) V x)) = _
    rw [IsScalarTower.algebraMap_apply V JW S,← IsScalarTower.algebraMap_apply (pdInfinityRing W) V JW,
      IsScalarTower.algebraMap_apply (pdInfinityRing W) (pdAffineIntersection W) JW,er]
    exact (DFunLike.congr_fun gt _).trans (bf x)
  have gl (x) : G (a (l x)) = pull (i x).val := (DFunLike.congr_fun ga _).trans (hl x)
  have gr (x) : G (z (r x)) = pull (j x).val := (DFunLike.congr_fun gz _).trans (hr' x)
  have hu : IsUnit ((a.comp l) (traceFrobY W)) := by
    refine isUnit_iff_exists_inv.mpr ⟨z (r (traceFrobZ W)),hG ?_⟩
    rw [map_mul,AlgHom.comp_apply,gl,gr,← map_mul,← af,← bf,← map_mul]
    rw [show algebraMap W.CoordinateRing (pdAffineIntersection W) (traceFrobY W) *
        algebraMap (pdInfinityRing W) (pdAffineIntersection W) (traceFrobZ W) = 1 from
          (pdOverlapIso_coordinates W).2.2.2,map_one,map_one,map_one]
  obtain ⟨w,hw⟩ := transport_vertical_lift (X:=pdAffineIntersection W) (traceFrobY W) (a.comp l) hu
  have gw : G.comp w = pull.comp f := by
    apply transport_vertical_ext (traceFrobY W)
    intro x
    rw [AlgHom.comp_apply,hw,AlgHom.comp_apply,gl,AlgHom.comp_apply,af]
  refine ⟨l,r,w,hw,fun x => hG ?_,G,hG,eg,fun x => DFunLike.congr_fun gw x⟩
  exact (DFunLike.congr_fun gw _).trans ((congrArg pull (bf x)).trans (gr x).symm)
#print axioms transport_vertical_maps
end Q484.Crystal
