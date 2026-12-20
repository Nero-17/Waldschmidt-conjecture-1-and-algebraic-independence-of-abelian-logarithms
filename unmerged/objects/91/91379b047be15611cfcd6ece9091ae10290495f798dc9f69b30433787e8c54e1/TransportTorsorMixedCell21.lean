import Q484.CrystalFull.TransportTorsorMixed21
import Q484.CrystalFull.TransportTorsorGrid21

namespace Q484.Crystal
universe u

theorem torsorMixedCell21 {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] (W : WeierstrassCurve.Affine R) [W.IsElliptic] {J : Type u}
    (E : PrimitiveSystem R (pdAffineIntersection W) S J) (v : R × R)
    (ρ : A →+* S) (old new h k : A) (i j i' j' : J) (s t s' t' : S) :
    let z := ((traceTransportBasis W).vector v).val
    let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
    let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1
    ρ old = E.f i z.2 - E.integral i j ω - s + t →
    ρ new = E.f i' z.2 - E.integral i' j' ω - s' + t' →
    ρ h = E.integral i i' η + s - s' →
    ρ k = E.integral j j' ω + t - t' →
    torsorCell21 ρ old new h k := by
  intro z ω η ho hn hh hk
  refine ⟨Bool × J, torsorMixed21 W E v, torsorMixedAdd21 W E v,
    (false,i),(true,j),(false,i'),(true,j'),s,t,s',t',?_,?_,?_,?_⟩
  · rw [(torsorMixedRead21 W E v i j).2.1]
    exact ho
  · rw [(torsorMixedRead21 W E v i' j').2.1]
    exact hn
  · rw [neg_injective ((torsorMixedRead21 W E v i i').1)]
    exact hh
  · rw [neg_injective ((torsorMixedRead21 W E v j j').2.2.2)]
    exact hk

#print axioms torsorMixedCell21
end Q484.Crystal
