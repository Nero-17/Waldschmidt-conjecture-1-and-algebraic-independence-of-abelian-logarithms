import Q484.CrystalFull.TransportArrowMergePotential20
namespace Q484.Crystal
open KaehlerDifferential
universe u
set_option maxHeartbeats 2800000
theorem arrowMergeShift20 {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] {J : Type u}
    (E : PrimitiveSystem R (pdAffineIntersection W) S J)
    (v : R × R) (i j k m : J) (s t : S) :
    let z := ((traceTransportBasis W).vector v).val
    let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
    let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1
    let a := E.integral i k η
    let b := E.integral j m ω
    let x := E.f i z.2 - E.integral i j ω
    let y := E.f k z.2 - E.integral k m ω
    y - (s+a) + (t+b) = x - s + t ∧
    -y - (t+b) + (s+a) = -x - t + s := by
  intro z ω η a b x y
  obtain ⟨_,_,cross,left,right⟩ := arrowMergePotential20 W E v i
  have h : y - x = a - b := by
    unfold x y a b
    rw [← cross k m,← cross i j,← neg_neg (E.integral i k η),
      ← left i k,← neg_neg (E.integral j m ω),← right j m]
    abel
  rw [sub_eq_iff_eq_add.mp h]
  constructor <;> abel
#print axioms arrowMergeShift20
end Q484.Crystal
