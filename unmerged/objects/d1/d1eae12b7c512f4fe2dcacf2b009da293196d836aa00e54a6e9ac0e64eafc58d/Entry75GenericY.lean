import Q484.JointCrystal.Entry75GenericForm
import Q484.Crystal.TraceGenericTranslate

namespace Q484.JointCrystal
open Q484.Crystal
variable {k : Type*} [Field k] (W : WeierstrassCurve.Affine k) [W.IsElliptic]

theorem entry75GenericEquation :
    (W.map (algebraMap k W.FunctionField)).toAffine.Equation
      (traceGenericX W) (traceGenericY W) :=
  (trace_generic_nonsingular W).1

theorem entry75GenericY [CharZero k] :
    traceGenericY W + (algebraMap k W.FunctionField W.a₁ * traceGenericX W +
      algebraMap k W.FunctionField W.a₃) / 2 ≠ 0 := by
  intro h
  apply transport_generic_denom_ne W
  have hn : (2 : W.FunctionField) ≠ 0 := by
    rw [← map_ofNat (algebraMap k W.FunctionField) 2]
    exact (map_ne_zero_iff _ (algebraMap k W.FunctionField).injective).mpr (by norm_num)
  have eq := congrArg (fun z : W.FunctionField => 2 * z) h
  dsimp only at eq
  rw [mul_add, mul_div_cancel₀ _ hn, mul_zero, ← add_assoc] at eq
  exact eq

#print axioms entry75GenericEquation
#print axioms entry75GenericY
end Q484.JointCrystal
