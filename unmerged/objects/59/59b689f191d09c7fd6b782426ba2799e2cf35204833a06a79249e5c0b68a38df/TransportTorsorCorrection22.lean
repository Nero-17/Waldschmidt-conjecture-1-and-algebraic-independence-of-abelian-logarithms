import Q484.CrystalFull.TransportTorsorEdge22
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u

theorem torsorEdgeCorrection22 {R T : Type u} [CommRing R] [CommRing T]
    [Algebra R T] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    {N : ℕ} (pos : 0 < N) (ht : (N : T) = 0)
    {M : Ideal T} (e : DividedPowers M) {J : Type*}
    (P : TracePathAtlas R T (pdAffineIntersection W) M N J)
    (i j k l : J) (v : R × R) :
    let z := ((traceTransportBasis W).vector v).val
    let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1
    let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
    P.f k z.2 - P.integral e pos ht k l ω - (P.f i z.2 - P.integral e pos ht i j ω) =
      P.integral e pos ht i k η - P.integral e pos ht j l ω := by
  intro z η ω
  have hc : η - ω = KaehlerDifferential.D R (pdAffineIntersection W) z.2 :=
    sub_eq_zero.mp ((traceTransportBasis W).vector v).property
  have eq := P.integral_exact e pos ht i k z.2
  rw [← hc,map_sub] at eq
  have a := DFunLike.congr_fun (P.integral_triangle e pos ht i k l) ω
  have b := DFunLike.congr_fun (P.integral_triangle e pos ht i j l) ω
  simp only [LinearMap.add_apply] at a b
  linear_combination -eq + a - b

#print axioms torsorEdgeCorrection22
end Q484.CrystalFull
