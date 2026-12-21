import Q484.Crystal.ExceptionNeroFirstCMShiftActualRowsN7
import Q484.Crystal.ExceptionNeroFirstCMShiftActualRawN7

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency true

theorem firstCMShiftRealRawN7 {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    (z : O) (hz : z^2+z+1=0) [(firstCMCurve z).IsElliptic]
    (u : R) (hu : u^2+u+1=0) [(firstCMCurve u).IsElliptic]
    (eq : algebraMap O R z = u) (n : ℕ) (hn : (3:R)^n=0) :
    let W := firstCMCurve z
    let P := Classical.choose (firstCMShiftReal z hz)
    let T := traceAffineCoords W W P () ()
    firstCMShiftRawN7 (LinearEquiv.refl O (O × O)) T u hu n hn := by
  intro W P T
  have rows := firstCMShiftActualRowsN7 z hz u hu eq
  exact firstCMShiftActualRawN7 T u hu n hn rows.1 rows.2

#print axioms firstCMShiftRealRawN7
end Q484.Crystal.NeroFirstCopy
