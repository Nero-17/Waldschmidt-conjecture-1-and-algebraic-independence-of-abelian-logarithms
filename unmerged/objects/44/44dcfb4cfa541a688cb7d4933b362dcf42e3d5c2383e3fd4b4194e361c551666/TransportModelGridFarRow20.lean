import Q484.CrystalFull.TransportModelGridNatural20
import Q484.CrystalFull.TransportModelGridRestriction20
import Q484.CrystalFull.TransportArrowMergePotential20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency true
theorem pdModelGridFarRow20 {R U V T : Type u} [CommRing R] [CommRing U] [CommRing V] [CommRing T]
    [Algebra R U] [Algebra R V] [Algebra R T] {I : Ideal R} (g : DividedPowers I)
    {N : ℕ} (pos : 0 < N) (hN : (N : R) = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    {K : Ideal U} {M : Ideal V} {J : Ideal T}
    {d : DividedPowers K} {h : DividedPowers M} {e : DividedPowers J}
    (hg : g.IsDPMorphism h (algebraMap R V))
    (p : U →ₐ[R] T) (q : V →ₐ[R] T)
    (hp : d.IsDPMorphism e p.toRingHom) (hq : h.IsDPMorphism e q.toRingHom)
    {L L' L'' : Type u} {hu : (N : U) = 0} {hv : (N : V) = 0} {ht : (N : T) = 0}
    {E : PrimitiveSystem R (pdInfinityRing W) U L}
    {F : PrimitiveSystem R (pdAffineIntersection W) V L'}
    {G : PrimitiveSystem R (pdAffineIntersection W) T L''}
    (P : TraceChartSystem E K d pos hu) (Q : TraceChartSystem F M h pos hv)
    (H : TraceChartSystem G J e pos ht)
    (i j : L) (k m : L') (a b c : L'')
    (hi : p.comp (E.f i) = (G.f c).comp (IsScalarTower.toAlgHom R (pdInfinityRing W) (pdAffineIntersection W)))
    (hj : p.comp (E.f j) = (G.f b).comp (IsScalarTower.toAlgHom R (pdInfinityRing W) (pdAffineIntersection W)))
    (hk : q.comp (F.f k) = G.f a) (hm : q.comp (F.f m) = G.f c)
    (v : R × R) (s t : U) (s' t' : V) (hs : p s = q s') :
    let z := ((traceTransportBasis W).vector v).val
    let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
    q t' - p t = G.f a z.2 - G.integral a b ω →
    p (-E.integral i j z.1.2 - s + t) = q (-(F.f k z.2 - F.integral k m ω) - s' + t') := by
  intro z ω split
  letI := trace_transport_overlap_localization W
  have l := pdModelGridRestriction20 W (AdjoinRoot.root (pdInfinityPolynomial W)) p hp P H i j c b hi hj z.1.2
  have r := pdModelGridNatural20 g pos hN W hg q hq Q H k m a c hk hm ω
  have f : q (F.f k z.2) = G.f a z.2 := DFunLike.congr_fun hk z.2
  obtain ⟨_,_,cross,_,right⟩ := arrowMergePotential20 W G v a
  rw [map_add,map_sub,map_neg,map_add,map_sub,map_neg,map_sub,hs,l,r,f,sub_eq_iff_eq_add.mp split]
  rw [← cross a c,← cross a b,← right c b]
  abel
#print axioms pdModelGridFarRow20
end Q484.CrystalFull

