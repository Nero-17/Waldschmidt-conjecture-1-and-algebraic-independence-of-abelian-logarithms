import Q484.CrystalFull.TransportPowerKillBaseKernel
import Q484.CrystalFull.TransportLiftSquareHenselReduced
namespace Q484.Crystal
universe u
set_option maxHeartbeats 4000000
variable {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
theorem transport_reference_square (W : WeierstrassCurve.Affine R)
    {S T : Type u} [CommRing S] [CommRing T]
    [Algebra W.CoordinateRing S] [Algebra (W.map (algebraMap R K)).CoordinateRing T]
    (c : S →+* T)
    (hc : ∀ x, c (algebraMap W.CoordinateRing S x) =
      algebraMap (W.map (algebraMap R K)).CoordinateRing T ((traceCurveExtension W K).affine x))
    (l : pdAffineIntersection W →+* S)
    (r : pdAffineIntersection (W.map (algebraMap R K)) →+* T)
    (hl : ∀ x, l (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap W.CoordinateRing S x)
    (hr : ∀ x, r (algebraMap (W.map (algebraMap R K)).CoordinateRing
       (pdAffineIntersection (W.map (algebraMap R K))) x) =
       algebraMap (W.map (algebraMap R K)).CoordinateRing T x) :
    ∀ z, c (l (traceTransportOverlapMap W z)) =
      r (traceTransportOverlapMap (W.map (algebraMap R K)) ((traceCurveExtension W K).infinity z)) := by
  have eq : c.comp l = r.comp (traceCurveExtension W K).both.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (traceFrobY W))
    apply RingHom.ext
    intro x
    change c (l (algebraMap W.CoordinateRing (pdAffineIntersection W) x)) =
      r ((traceCurveExtension W K).both (algebraMap W.CoordinateRing (pdAffineIntersection W) x))
    rw [hl,hc,(traceCurveExtension W K).left,hr]
  intro z
  rw [← (traceCurveExtension W K).right]
  exact DFunLike.congr_fun eq _
theorem transport_reference_tower (W : WeierstrassCurve.Affine R)
    {V J S : Type u} [CommRing V] [CommRing J] [CommRing S]
    [Algebra W.CoordinateRing J] [Algebra (pdInfinityRing W) J] [Algebra V J]
    [Algebra (pdAffineIntersection W) J] [Algebra (pdInfinityRing W) V]
    [IsScalarTower W.CoordinateRing (pdAffineIntersection W) J]
    [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) J]
    [IsScalarTower (pdInfinityRing W) V J]
    [Algebra V S] [Algebra W.CoordinateRing S] [Algebra J S]
    [IsScalarTower V J S] [IsScalarTower W.CoordinateRing J S] :
    ∃ l : pdAffineIntersection W →+* S,
      (∀ x, l (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap W.CoordinateRing S x) ∧
      ∀ z, l (traceTransportOverlapMap W z) = algebraMap V S (algebraMap (pdInfinityRing W) V z) := by
  refine ⟨(algebraMap J S).comp (algebraMap (pdAffineIntersection W) J),?_,?_⟩
  · intro x
    rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply W.CoordinateRing (pdAffineIntersection W) J,
      ← IsScalarTower.algebraMap_apply W.CoordinateRing J S]
  · intro z
    change algebraMap J S (algebraMap (pdAffineIntersection W) J
      (algebraMap (pdInfinityRing W) (pdAffineIntersection W) z)) = _
    rw [← IsScalarTower.algebraMap_apply (pdInfinityRing W) (pdAffineIntersection W) J,
      IsScalarTower.algebraMap_apply (pdInfinityRing W) V J,← IsScalarTower.algebraMap_apply V J S]
#print axioms transport_reference_square
#print axioms transport_reference_tower
end Q484.Crystal
