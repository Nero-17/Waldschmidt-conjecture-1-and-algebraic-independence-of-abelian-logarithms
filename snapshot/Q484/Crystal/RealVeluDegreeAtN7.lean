import Q484.Crystal.RealVeluDegreeN7
import Q484.Crystal.RealVeluFiniteN7

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.CrystalFull Q484.Height WeierstrassCurve.Affine
set_option maxHeartbeats 2500000

theorem firstDeuringRealVeluDegreeAtN7 {L : Type} [Field L] [CharZero L] [DecidableEq L]
    [Infinite L] [IsAlgClosed L] (law : TraceGenericFiber L)
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (φ : V.Point →+ W.Point)
    (j : Fin 4) (H : AddSubgroup V.Point) (hk : φ.ker = H)
    (card : Nat.card H = firstDenominator j ^ 2)
    (pull : W.FunctionField →ₐ[L] V.FunctionField) (ev : tracePullEval A φ pull) :
    letI := pull.toRingHom.toAlgebra
    Module.finrank W.FunctionField V.FunctionField = firstDenominator j ^ 2 := by
  have hc : Nat.card φ.ker = firstDenominator j ^ 2 := by rw [hk,card]
  have nz : firstDenominator j ^ 2 ≠ 0 := by fin_cases j <;> decide
  letI : Finite φ.ker := Nat.finite_of_card_ne_zero (hc.trans_ne nz)
  exact (firstDeuringRealVeluDegreeN7 law A φ pull ev).trans hc

#print axioms firstDeuringRealVeluDegreeAtN7
end Q484.Crystal.NeroFirstCopy
