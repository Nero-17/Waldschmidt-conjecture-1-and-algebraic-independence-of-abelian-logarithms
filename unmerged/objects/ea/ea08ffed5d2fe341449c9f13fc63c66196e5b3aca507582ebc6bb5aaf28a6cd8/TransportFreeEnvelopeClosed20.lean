import Q484.CrystalFull.TransportFreeBaseRel20
import Q484.CrystalFull.TransportFreeEnvelopeUniversal20
import Q484.CrystalFull.TransportFreeAugmented19
namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
universe u
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
variable {R : Type u} [CommRing R] {D₀ : Ideal R} {g : DividedPowers D₀}
    {N q : ℕ} {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]

theorem freeEnvelopeClosed20 (P : TraceFrobAction g N A W q) (v : R × R)
    {D : Type u} [CommRing D] [Algebra R D] {J : Ideal D} (e : DividedPowers J)
    (a b : pdAffineIntersection W →ₐ[R] D)
    {K : Ideal (pdAffineIntersection A)} (d : DividedPowers K)
    (hK : K = D₀.map (algebraMap R (pdAffineIntersection A)))
    (hd : g.IsDPMorphism d (algebraMap R (pdAffineIntersection A)))
    {pos : 0 < N} {hs : (N : pdAffineIntersection A) = 0}
    (H : TraceChartSystem P.cover.both K d pos hs)
    (y : D →ₐ[R] pdAffineIntersection A) (hy : e.IsDPMorphism d y.toRingHom)
    (yi : y.comp a = P.cover.both.f (P.cover.l P.start))
    (yj : y.comp b = P.cover.both.f (P.cover.r P.stop)) (t : D) :
    let z := ((traceTransportBasis W).vector v).val
    let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
    let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1
    KaehlerDifferential.D R D t + freeFormPull b ω - freeFormPull a η ∈ freePDRelations R e →
    kahlerTotalNext R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)
      ((P.cover.left.pull P.start z.1.1,P.cover.right.pull P.stop z.1.2),y t) = 0 := by
  intro z ω η h
  have pull (i) (w : Ω[pdAffineIntersection W⁄R]) :
      freeFormPull (P.cover.both.f i) w = P.cover.both.pull i w := by
    refine kahler_add_ext _ _ ?_ w
    intro c u
    rw [freeFormPull_pair,H.pair,← H.ef]
  have eq := freeFormPull_baseRel g d e hK hd y hy _ h
  rw [map_sub,map_add,freeFormPull_D,freeFormPull_comp,freeFormPull_comp,
    yi,yj,pull,pull] at eq
  unfold ω η at eq
  rw [P.cover.lp,P.cover.rp] at eq
  change KaehlerDifferential.map R R A.CoordinateRing (pdAffineIntersection A)
      (P.cover.left.pull P.start z.1.1) -
    KaehlerDifferential.map R R (pdInfinityRing A) (pdAffineIntersection A)
      (P.cover.right.pull P.stop z.1.2) - KaehlerDifferential.D R _ (y t) = 0
  rw [← sub_eq_zero.mp eq]
  abel
#print axioms freeEnvelopeClosed20
end Q484.CrystalFull
