import Q484.Crystal.ExceptionNeroFirstCMShiftLayerPDN7
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 7200000
set_option backward.isDefEq.respectTransparency true
def firstCMShiftReadN7 {R : Type} [CommRing R] (ζ : R) (hz : ζ^2+ζ+1=0)
    [(firstCMCurve ζ).IsElliptic] (n : ℕ) (hn : (3:R)^n=0) (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
    let W := firstCMCurve ζ
    let F := Classical.choose (firstCMShiftReal ζ hz)
    let P := Classical.choose (firstCMShiftLayerPDN7 ζ hz n hn)
    let Q := Classical.choose (Classical.choose_spec (firstCMShiftLayerPDN7 ζ hz n hn))
    let S := Classical.choose (Classical.choose_spec (Classical.choose_spec (firstCMShiftLayerPDN7 ζ hz n hn)))
    let e := (pdChartEquiv P Q S).trans (curveCechForms R W.CoordinateRing
      (pdInfinityRing W) (pdAffineIntersection W)).symm
    let b := (traceTransportBasis W).equiv.trans e.symm
    ∃ u : Module.End R (pdChartSquare P Q S).H1,
      (∀ z : LinearMap.ker (pdChartSquare P Q S).next, ∃ w : LinearMap.ker (pdChartSquare P Q S).next,
        ((P.forms w.val.1.1,Q.forms w.val.1.2),w.val.2) =
          F.oneMap () () ((P.forms z.val.1.1,Q.forms z.val.1.2),z.val.2) ∧
        u (firstPDMk (pdChartSquare P Q S) z) = firstPDMk (pdChartSquare P Q S) w) ∧
      A = traceTransportRowMatrix (b.symm.toLinearMap.comp (u.comp b.toLinearMap))

theorem firstCMShiftReadRowsN7 {R : Type} [CommRing R] (ζ : R) (hz : ζ^2+ζ+1=0)
    [(firstCMCurve ζ).IsElliptic] (n : ℕ) (hn : (3:R)^n=0)
    (A : Matrix (Fin 2) (Fin 2) R) (read : firstCMShiftReadN7 ζ hz n hn A) :
    A = traceAffineRows (firstCMCurve ζ) (firstCMCurve ζ)
      (Classical.choose (firstCMShiftReal ζ hz)) () () := by
  obtain ⟨u,hu,hA⟩ := read
  have rows := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (firstCMShiftLayerPDN7 ζ hz n hn))) u hu
  rw [hA]
  apply congrArg traceTransportRowMatrix
  exact LinearMap.ext rows
#print axioms firstCMShiftReadRowsN7
end Q484.Crystal.NeroFirstCopy