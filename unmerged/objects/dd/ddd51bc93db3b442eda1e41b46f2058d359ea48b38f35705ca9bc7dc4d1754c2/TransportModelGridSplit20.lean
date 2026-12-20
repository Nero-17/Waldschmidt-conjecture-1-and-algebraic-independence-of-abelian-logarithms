import Q484.CrystalFull.TransportModelGridNatural20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true

theorem pdModelGridSplit20 {R B C U V : Type u}
    [CommRing R] [CommRing B] [CommRing C] [CommRing U] [CommRing V]
    [Algebra R B] [Algebra R C] [Algebra R U] [Algebra R V]
    [Algebra B U] [Algebra C U] [IsScalarTower R B U] [IsScalarTower R C U]
    {I : Ideal R} (g : DividedPowers I) {N : ℕ} (pos : 0 < N) (hN : (N : R) = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    {K : Ideal U} {M : Ideal V} {d : DividedPowers K} {h : DividedPowers M}
    (hg : g.IsDPMorphism d (algebraMap R U))
    (p : U →ₐ[R] V) (hp : d.IsDPMorphism h p.toRingHom)
    {L J H L' : Type u} {hs : (N : U) = 0} {ht : (N : V) = 0}
    (P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
      B C U L J H)
    {F : PrimitiveSystem R (pdAffineIntersection W) V L'}
    (Q : TraceChartSystem P.both K d pos hs) (G : TraceChartSystem F M h pos ht)
    (i : L) (j : J) (k m : L')
    (hi : p.comp (P.both.f (P.l i)) = F.f k)
    (hj : p.comp (P.both.f (P.r j)) = F.f m)
    (v : R × R) {s : B} {t : C}
    (st : algebraMap B U s - algebraMap C U t =
      (P.oneMap i j ((traceTransportBasis W).vector v).val).2) :
    let z := ((traceTransportBasis W).vector v).val
    let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
    p (algebraMap B U s) - p (algebraMap C U t) = F.f k z.2 - F.integral k m ω := by
  intro z ω
  change algebraMap B U s - algebraMap C U t =
    P.both.f (P.l i) z.2 - P.both.integral (P.l i) (P.r j) ω at st
  have hf : p (P.both.f (P.l i) z.2) = F.f k z.2 := DFunLike.congr_fun hi z.2
  rw [← map_sub,st,map_sub,hf,
    pdModelGridNatural20 g pos hN W hg p hp Q G (P.l i) (P.r j) k m hi hj ω]

#print axioms pdModelGridSplit20
end Q484.CrystalFull
