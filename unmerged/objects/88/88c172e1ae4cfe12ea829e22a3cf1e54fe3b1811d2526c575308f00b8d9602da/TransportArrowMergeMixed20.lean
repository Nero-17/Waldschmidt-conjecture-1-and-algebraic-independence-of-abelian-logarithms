import Q484.CrystalFull.TransportArrowMergePotential20
namespace Q484.Crystal
open KaehlerDifferential
universe u
set_option maxHeartbeats 2400000
theorem arrowMergeSame20 {R S X : Type u} [CommRing R] [CommRing S] [CommRing X]
    [Algebra R S] [Algebra R X] {J : Type u}
    (E : PrimitiveSystem R X S J) (i j : J) (ω : Ω[X⁄R]) (s t : S) :
    (E.pull i ω - D R S s) - (E.pull j ω - D R S t) =
      D R S (-E.integral i j ω - s + t) := by
  rw [map_add,map_sub,map_neg,E.dI]
  abel
theorem arrowMergeMixed20 {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] {J : Type u}
    (E : PrimitiveSystem R (pdAffineIntersection W) S J) (v : R × R)
    (i j : J) (s t : S) :
    let z := ((traceTransportBasis W).vector v).val
    let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
    let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1
    let c := E.f i z.2 - E.integral i j ω
    (E.pull i η - D R S s) - (E.pull j ω - D R S t) = D R S (c - s + t) ∧
    (E.pull j ω - D R S s) - (E.pull i η - D R S t) = D R S (-c - s + t) := by
  intro z ω η c
  obtain ⟨hL,hM,hLM,_⟩ := arrowMergePotential20 W E v i
  have dc : D R S c = E.pull i η - E.pull j ω := by
    unfold c
    rw [← hLM i j,map_sub,hL i,hM j]
    abel
  rw [map_add,map_add,map_sub (D R S) c s,map_sub (D R S) (-c) s,map_neg,dc]
  constructor <;> abel
#print axioms arrowMergeSame20
#print axioms arrowMergeMixed20
end Q484.Crystal

