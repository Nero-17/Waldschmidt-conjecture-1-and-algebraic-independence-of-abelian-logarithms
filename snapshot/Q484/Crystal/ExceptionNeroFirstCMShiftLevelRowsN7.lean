import Q484.Crystal.ExceptionNeroFirstCMShiftLevelDownN7
import Q484.Crystal.ExceptionNeroFirstCMShiftScalarN7

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 9800000
set_option backward.isDefEq.respectTransparency true

theorem firstCMShiftLevelRowsN7 {L : Type} [Field L] (B : ValuationSubring L)
    {m n : ℕ} (h : m ≤ n)
    (z : B) (hz : z^2+z+1=0) [(firstCMCurve z).IsElliptic]
    (u : firstCMLevelRing B n) (hu : u^2+u+1=0) [(firstCMCurve u).IsElliptic]
    (v : firstCMLevelRing B m) (hv : v^2+v+1=0) [(firstCMCurve v).IsElliptic]
    (eu : algebraMap B (firstCMLevelRing B n) z = u)
    (ev : algebraMap B (firstCMLevelRing B m) z = v) :
    (traceAffineRows (firstCMCurve u) (firstCMCurve u)
      (Classical.choose (firstCMShiftReal u hu)) () ()).map (firstCMLevelDownN7 B h) =
    traceAffineRows (firstCMCurve v) (firstCMCurve v)
      (Classical.choose (firstCMShiftReal v hv)) () () := by
  have en := firstCMShiftScalarN7 z hz u hu eu
  have em := firstCMShiftScalarN7 z hz v hv ev
  dsimp only at en em
  rw [← en, ← em]
  ext i j
  exact firstCMLevelDownN7_map B h _

#print axioms firstCMShiftLevelRowsN7
end Q484.Crystal.NeroFirstCopy
