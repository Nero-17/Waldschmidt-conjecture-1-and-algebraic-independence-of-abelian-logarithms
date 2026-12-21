import Q484.Crystal.ExceptionNeroFirstCMShiftScalarN7
import Q484.Crystal.ExceptionNeroFirstCMShiftSameN7

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true

theorem firstCMShiftCommonRowsN7 {O R K : Type} [CommRing O] [CommRing R]
    [Field K] [CharZero K] [Algebra O R] [Algebra O K]
    (z : O) (hz : z^2+z+1=0) [(firstCMCurve z).IsElliptic]
    (u : R) (hu : u^2+u+1=0) [(firstCMCurve u).IsElliptic]
    (v π : K) (hv : v^2+v+1=0) [(firstCMCurve v).IsElliptic]
    (eu : algebraMap O R z = u) (ev : algebraMap O K z = v) (hp : π^2=v-1) :
    let P := Classical.choose (firstCMShiftReal z hz)
    let Q := Classical.choose (firstCMShiftReal u hu)
    let C := Classical.choose (firstCMShiftCover v hv)
    let M := traceAffineRows (firstCMCurve z) (firstCMCurve z) P () ()
    M.map (algebraMap O R) = traceAffineRows (firstCMCurve u) (firstCMCurve u) Q () () ∧
    M.map (algebraMap O K) = traceAffineRows (firstCMCurve v) (firstCMCurve v) C () () := by
  intro P Q C M
  refine ⟨firstCMShiftScalarN7 z hz u hu eu, ?_⟩
  refine Eq.trans (firstCMShiftScalarN7 z hz v hv ev) ?_
  have same : C.homologyMap () () =
      (Classical.choose (firstCMShiftReal v hv)).homologyMap () () :=
    firstCMShiftSame v π hv hp
  unfold traceAffineRows traceAffineCoords
  rw [same]

#print axioms firstCMShiftCommonRowsN7
end Q484.Crystal.NeroFirstCopy
