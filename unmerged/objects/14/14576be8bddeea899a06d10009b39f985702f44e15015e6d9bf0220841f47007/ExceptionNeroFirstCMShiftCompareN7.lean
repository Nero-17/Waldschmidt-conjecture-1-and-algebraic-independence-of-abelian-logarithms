import Q484.Crystal.ExceptionNeroFirstCMShiftCoverN7
import Q484.Crystal.ExceptionNeroFirstCMShiftBasisN7
import Q484.Crystal.ExceptionNeroFirstCMShiftDeltaN7
namespace Q484.Crystal.NeroFirstCopy
open Module KaehlerDifferential
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftCompare {K H : Type} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
    (ζ π : K) (hz : ζ^2+ζ+1=0) (hp : π^2=ζ-1) (T : Module.End K H) :
    let W := firstCMCurve ζ
    letI : W.IsElliptic := firstCMCurveEllipticN7 ζ hz
    ∀ (c : H ≃ₗ[K] (curveCech K W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).homology),
    (∀ P : PrimitiveCover K W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) Unit Unit (Unit ⊕ Unit),
      P.left.f () (traceFrobX W) = algebraMap K W.CoordinateRing (ζ^2) * (traceFrobX W+1) →
      P.left.f () (traceFrobY W) = traceFrobY W →
      P.right.f () (traceFrobT W) = algebraMap K (pdInfinityRing W) (ζ^2) * (traceFrobT W + traceFrobZ W) →
      P.right.f () (traceFrobZ W) = traceFrobZ W →
      (∀ x y, P.left.pull () (x • D K W.CoordinateRing y) =
        P.left.f () x • D K W.CoordinateRing (P.left.f () y)) →
      ∀ z, c (T z) = P.homologyMap () () (c z)) →
    let e := (traceTransportBasis W).equiv.trans c.symm
    ∃ (P : PrimitiveCover K W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) Unit Unit (Unit ⊕ Unit))
      (b : Basis (Fin 2) K H),
      (∀ x y, P.left.pull () (x • D K W.CoordinateRing y) =
        P.left.f () x • D K W.CoordinateRing (P.left.f () y)) ∧
      P.left.f () (traceFrobX W) = algebraMap K W.CoordinateRing (ζ^2) * (traceFrobX W+1) ∧
      P.left.f () (traceFrobY W) = traceFrobY W ∧
      (∀ x, (traceTransportBasis W).equiv (e.symm (T (e x))) =
        P.homologyMap () () ((traceTransportBasis W).equiv x)) ∧
      b 0 = π⁻¹ • e (1,0) ∧ b 1 = π⁻¹ • e (1,0) + π • e (0,1) ∧
      T (b 0) = ζ^2 • b 0 ∧ T (b 1) = (ζ^2)^2 • b 1 := by
  intro W
  letI : W.IsElliptic := firstCMCurveEllipticN7 ζ hz
  intro c natural e
  have hn : π ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2≠0)] at hp
    rw [sub_eq_zero.mp hp.symm] at hz
    norm_num at hz
  obtain ⟨P,h,hx,hy,ht,hz'⟩ := firstCMShiftCover ζ hz
  obtain ⟨b,h0,h1⟩ := firstCMScaleBasisN7 e π hn
  have nat : ∀ x, (traceTransportBasis W).equiv (e.symm (T (e x))) =
        P.homologyMap () () ((traceTransportBasis W).equiv x) := by
    intro x
    have eq := natural P hx hy ht hz' h (e x)
    simpa [e] using eq
  refine ⟨P,b,h,hx,hy,nat,h0,h1,?_⟩
  rw [h0,h1]
  exact firstCMCurveActual ζ π hz hp P () () h hx hy e T nat
#print axioms firstCMShiftCompare
end Q484.Crystal.NeroFirstCopy
