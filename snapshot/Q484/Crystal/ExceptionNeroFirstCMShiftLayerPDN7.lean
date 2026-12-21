import Q484.Crystal.ExceptionNeroFirstCMShiftAffCoordN7
import Q484.Crystal.ExceptionNeroFirstCMShiftH1N7
import Q484.Crystal.ExceptionNeroFirstCMShiftScalarN7
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 7200000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftLayerPDN7 {R : Type} [CommRing R] (ζ : R) (hz : ζ^2+ζ+1=0)
    [(firstCMCurve ζ).IsElliptic] (n : ℕ) (hn : (3:R)^n=0) :
    let W := firstCMCurve ζ
    let F := Classical.choose (firstCMShiftReal ζ hz)
    ∃ (P : PDCoordinate R W.CoordinateRing) (Q : PDCoordinate R (pdInfinityRing W))
      (S : PDCoordinate R (pdAffineIntersection W)),
      let e := (pdChartEquiv P Q S).trans (curveCechForms R W.CoordinateRing
        (pdInfinityRing W) (pdAffineIntersection W)).symm
      let b := (traceTransportBasis W).equiv.trans e.symm
      ∀ (u : Module.End R (pdChartSquare P Q S).H1),
      (∀ z : LinearMap.ker (pdChartSquare P Q S).next, ∃ w : LinearMap.ker (pdChartSquare P Q S).next,
        ((P.forms w.val.1.1,Q.forms w.val.1.2),w.val.2) =
          F.oneMap () () ((P.forms z.val.1.1,Q.forms z.val.1.2),z.val.2) ∧
        u (firstPDMk (pdChartSquare P Q S) z) = firstPDMk (pdChartSquare P Q S) w) →
      ∀ x : R × R, b.symm (u (b x)) = traceAffineCoords W W F () () x := by
  intro W F
  obtain ⟨⟨P⟩,⟨S⟩⟩ := firstCMShiftAffCoordN7 ζ hz n hn
  obtain ⟨Q⟩ := firstCMShiftInfCoordN7 ζ hz n hn
  refine ⟨P,Q,S,?_⟩
  intro e b u hu x
  have h : e (u (b x)) = F.homologyMap () () (e (b x)) :=
    firstPDLocalH1 P Q S F () () u hu (b x)
  have he : e (b x) = (traceTransportBasis W).equiv x := e.apply_symm_apply _
  rw [he] at h
  exact congrArg (traceTransportBasis W).equiv.symm h
#print axioms firstCMShiftLayerPDN7
end Q484.Crystal.NeroFirstCopy