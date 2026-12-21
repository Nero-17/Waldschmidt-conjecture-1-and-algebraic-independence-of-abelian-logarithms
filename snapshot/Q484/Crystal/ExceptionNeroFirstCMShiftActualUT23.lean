import Q484.Crystal.ExceptionNeroFirstCMShiftActualRowsN7
import Q484.Crystal.FirstCMShiftActualEmbedRowsN7

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency true

theorem firstCMShiftActualUT23 {O K H : Type} [CommRing O] [Field K] [Algebra O K]
    [AddCommGroup H] [Module K H]
    (z : O) (hz : z^2+z+1=0) [(firstCMCurve z).IsElliptic]
    (u : K) (hu : u^2+u+1=0) [(firstCMCurve u).IsElliptic]
    (eq : algebraMap O K z = u) (g : (K × K) ≃ₗ[K] H) :
    let T := traceAffineCoords (firstCMCurve z) (firstCMCurve z)
      (Classical.choose (firstCMShiftReal z hz)) () ()
    let V := traceAffineCoords (firstCMCurve u) (firstCMCurve u)
      (Classical.choose (firstCMShiftReal u hu)) () ()
    let U := g.toLinearMap.comp (V.comp g.symm.toLinearMap)
    ∃ j : (O × O) →ₛₗ[algebraMap O K] H, j (1,0) = g (1,0) ∧ j (0,1) = g (0,1) ∧
      j (T (1,0)) = U (j (1,0)) ∧ j (T (0,1)) = U (j (0,1)) := by
  intro T V U
  have rows := firstCMShiftActualRowsN7 z hz u hu eq
  have act (x : K × K) : g (V x) = U (g x) := by
    change g (V x) = g (V (g.symm (g x)))
    rw [g.symm_apply_apply]
  exact firstCMShiftActualEmbedRowsN7 (algebraMap O K) g T U
    ((congrArg g rows.1).trans (act (1,0)))
    ((congrArg g rows.2).trans (act (0,1)))

#print axioms firstCMShiftActualUT23
end Q484.Crystal.NeroFirstCopy
