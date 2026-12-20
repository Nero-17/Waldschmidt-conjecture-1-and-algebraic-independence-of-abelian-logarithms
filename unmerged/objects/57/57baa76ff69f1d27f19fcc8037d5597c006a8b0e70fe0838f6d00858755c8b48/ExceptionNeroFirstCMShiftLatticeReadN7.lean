import Q484.Crystal.ExceptionNeroFirstCMShiftLatticeGenericN7
import Q484.Crystal.ExceptionNeroFirstCMShiftReadRowsN7

namespace Q484.Crystal.NeroFirstCopy
open KaehlerDifferential
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency true

theorem firstCMShiftLatticeReadN7 {R H : Type} [CommRing R] [AddCommGroup H] [Module R H]
    (ζ : R) (hz : ζ^2+ζ+1=0) [(firstCMCurve ζ).IsElliptic]
    (n : ℕ) (hn : (3:R)^n=0) (A : Matrix (Fin 2) (Fin 2) R) (U : Module.End R H) :
    let W := firstCMCurve ζ
    let F := Classical.choose (firstCMShiftReal ζ hz)
    let Y := kahlerChartSquare R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
    ∀ c : H ≃ₗ[R] Y.H1,
    let b₀ := ((traceTransportBasis W).equiv.trans
      (curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W))).trans c.symm
    (∀ z : LinearMap.ker Y.next,
      c (U (c.symm (firstPDMk Y z))) = firstPDMk Y (F.cycles () () z)) →
    A = traceTransportRowMatrix (b₀.symm.toLinearMap.comp (U.comp b₀.toLinearMap)) →
    firstCMShiftReadN7 ζ hz n hn A := by
  intro W F Y c b₀ act rows
  exact firstCMShiftLatticeGenericN7 F () ()
    ((traceTransportBasis W).equiv.trans (curveCechForms R W.CoordinateRing
      (pdInfinityRing W) (pdAffineIntersection W))) A U c act rows

#print axioms firstCMShiftLatticeReadN7
end Q484.Crystal.NeroFirstCopy
