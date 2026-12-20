import Q484.JointCrystal.Entry75GeometricDual

namespace Q484.JointCrystal
open Q484.Crystal Filter
variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] [Infinite k]
    (E : WeierstrassCurve k) [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]

theorem entry75NoZeroPull (A : TraceAtlas E.toAffine)
    (u : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField) :
    ¬ tracePullEval A 0 u := by
  intro h
  haveI : Infinite E.toAffine.Point := infinite_affine_points _
  have zero : u (traceGenericX E.toAffine) = u 0 := by
    apply trace_function_injective A.F A.regular
    apply Germ.coe_eq.mpr
    unfold tracePullEval at h
    filter_upwards [h] with p hp
    rw [hp.1, map_zero, map_zero]
    rfl
  have ox := A.ox
  rw [u.injective zero, map_zero, HahnSeries.order_zero] at ox
  omega

theorem entry75PullScalar (u : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField) :
    letI := u.toRingHom.toAlgebra
    letI := Algebra.toModule (R := E.toAffine.FunctionField) (A := E.toAffine.FunctionField)
    ∀ x y : E.toAffine.FunctionField, x • y = u x * y := by
  intro _ _ x y
  rfl

#print axioms entry75NoZeroPull
#print axioms entry75PullScalar
end Q484.JointCrystal
