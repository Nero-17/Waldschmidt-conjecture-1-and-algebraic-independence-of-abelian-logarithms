import Q484.Crystal.ExceptionNeroFirstCMShiftCoverN7
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftCech {R H : Type} [Field R] [CharZero R]
    [AddCommGroup H] [Module R H]
    (ζ π : R) (hz : ζ^2+ζ+1=0) (hp : π^2=ζ-1)
    [good : (firstCMCurve ζ).IsElliptic] (e : (R × R) ≃ₗ[R] H) :
    let W := firstCMCurve ζ
    ∃ (P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) Unit Unit (Unit ⊕ Unit))
      (T : Module.End R H),
      P.left.f () (traceFrobX W) = algebraMap R W.CoordinateRing (ζ^2) * (traceFrobX W+1) ∧
      P.left.f () (traceFrobY W) = traceFrobY W ∧
      P.right.f () (traceFrobT W) = algebraMap R (pdInfinityRing W) (ζ^2) * (traceFrobT W + traceFrobZ W) ∧
      P.right.f () (traceFrobZ W) = traceFrobZ W ∧
      (∀ x, (traceTransportBasis W).equiv (e.symm (T (e x))) =
        P.homologyMap () () ((traceTransportBasis W).equiv x)) ∧
      T (π⁻¹ • e (1,0)) = ζ^2 • (π⁻¹ • e (1,0)) ∧
      T (π⁻¹ • e (1,0) + π • e (0,1)) = (ζ^2)^2 • (π⁻¹ • e (1,0) + π • e (0,1)) := by
  intro W
  obtain ⟨P,h,hx,hy,ht,hz'⟩ := firstCMShiftCover ζ hz
  let b := (traceTransportBasis W).equiv
  let T : Module.End R H := e.toLinearMap.comp (b.symm.toLinearMap.comp
    ((P.homologyMap () ()).comp (b.toLinearMap.comp e.symm.toLinearMap)))
  have nat : ∀ x, b (e.symm (T (e x))) = P.homologyMap () () (b x) := by
    intro x
    simp [T]
  exact ⟨P,T,hx,hy,ht,hz',nat,firstCMCurveActual ζ π hz hp P () () h hx hy e T nat⟩
#print axioms firstCMShiftCech
end Q484.Crystal.NeroFirstCopy