import Q484.CrystalFull.TransportGenericSquare
namespace Q484.Crystal
open KaehlerDifferential
universe u
set_option maxHeartbeats 2100000
theorem arrowMergeCross20 {R : Type u} [CommRing R]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    {S : Type u} [CommRing S] [Algebra R S]
    (h : pdAffineIntersection W →ₐ[R] S) (v : R × R) (s t : S) :
    let z := ((traceTransportBasis W).vector v).val
    let f := h.comp (IsScalarTower.toAlgHom R W.CoordinateRing (pdAffineIntersection W))
    let g := h.comp (IsScalarTower.toAlgHom R (pdInfinityRing W) (pdAffineIntersection W))
    (pdPull f z.1.1 - D R S s) - (pdPull g z.1.2 - D R S t) = D R S (h z.2 - s + t) ∧
    (pdPull g z.1.2 - D R S s) - (pdPull f z.1.1 - D R S t) = D R S (-h z.2 - s + t) := by
  intro z f g
  have cl := ((traceTransportBasis W).vector v).property
  change KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1 -
    KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2 -
    D R (pdAffineIntersection W) z.2 = 0 at cl
  have eq := congrArg (pdPull h) (sub_eq_zero.mp cl)
  rw [map_sub,pdPull_D] at eq
  have hc : pdPull f z.1.1 - pdPull g z.1.2 = D R S (h z.2) := by
    unfold f g
    rw [← transport_pd_comp,← transport_pd_comp,transport_pd_tower,transport_pd_tower]
    exact eq
  rw [map_add,map_add,map_sub,map_sub,map_neg,← hc]
  constructor <;> abel
#print axioms arrowMergeCross20
end Q484.Crystal

