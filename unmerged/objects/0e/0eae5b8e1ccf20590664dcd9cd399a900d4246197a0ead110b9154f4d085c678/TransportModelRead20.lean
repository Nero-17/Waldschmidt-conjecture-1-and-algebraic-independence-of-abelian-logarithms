import Q484.CrystalFull.TransportModelFull20
import Q484.CrystalFull.TransportFreeEnvelopeUniversal20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
theorem pdModelRead20 {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I}
    {N q : ℕ} (pos : 0 < N) (hN : (N : R) = 0)
    {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]
    (P : TraceFrobAction g N A W q) (v : R × R) :
    ∃ w : R × R, standardAugmentedRead P v w ∧
      P.cover.homologyMap P.start P.stop ((traceTransportBasis W).equiv v) =
        (traceTransportBasis A).equiv w := by
  obtain ⟨D,hD,hA,J,e,a,b,_,ab,env,all⟩ := pdModelFull20 g pos hN W
  letI := hD
  letI := hA
  obtain ⟨t,_,hc,ht⟩ := all v
  obtain ⟨w,u,hu⟩ := (traceTransportBasis A).vector_span
    (P.cover.cycles P.start P.stop ((traceTransportBasis W).vector v))
  suffices read : standardAugmentedRead P v w from
    ⟨w,read,standardPDRead.eq P v w (standardAugmentedRead.read P v w read)⟩
  unfold standardAugmentedRead
  intro z i j ω K d pos' hs H k _ hd
  obtain ⟨x,⟨hx,xi,xi',diag⟩,_⟩ := ht A q P K d hs H hd i
  obtain ⟨y,⟨hy,yi,yj,value⟩,_⟩ := ht A q P K d hs H hd j
  have zero : P.cover.both.integral i i ω = 0 := by
    exact add_left_cancel ((P.cover.both.triangle i i i ω).symm.trans (add_zero _).symm)
  change x t = P.cover.both.f i z.2 - P.cover.both.integral i i ω at diag
  rw [zero,sub_zero] at diag
  let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1
  obtain ⟨f,df,fi,fj⟩ := freeEnvelopeUniversal20 H k i j e a b g hd env ab x y hx hy
    xi xi' yi yj t z.2 ω η diag hc
  refine ⟨f,u,df,fi,?_⟩
  rw [fj,value]
  exact hu
#print axioms pdModelRead20
end Q484.CrystalFull
