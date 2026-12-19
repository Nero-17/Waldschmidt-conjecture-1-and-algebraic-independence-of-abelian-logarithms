import Q484.Crystal.ExceptionNeroFirstCMShiftScalarN7

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency true

theorem firstCMShiftActualRowsN7 {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    (z : O) (hz : z^2+z+1=0) [(firstCMCurve z).IsElliptic]
    (u : R) (hu : u^2+u+1=0) [(firstCMCurve u).IsElliptic]
    (eq : algebraMap O R z = u) :
    let W := firstCMCurve z
    let V := firstCMCurve u
    let P := Classical.choose (firstCMShiftReal z hz)
    let Q := Classical.choose (firstCMShiftReal u hu)
    let T := traceAffineCoords W W P () ()
    let U := traceAffineCoords V V Q () ()
    (algebraMap O R (T (1,0)).1, algebraMap O R (T (1,0)).2) = U (1,0) ∧
    (algebraMap O R (T (0,1)).1, algebraMap O R (T (0,1)).2) = U (0,1) := by
  intro W V P Q T U
  have rows : (traceTransportRowMatrix T).map (algebraMap O R) =
      traceTransportRowMatrix U := firstCMShiftScalarN7 z hz u hu eq
  have entry (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M i j) rows
  exact ⟨Prod.ext (entry 0 0) (entry 0 1), Prod.ext (entry 1 0) (entry 1 1)⟩

#print axioms firstCMShiftActualRowsN7
end Q484.Crystal.NeroFirstCopy
