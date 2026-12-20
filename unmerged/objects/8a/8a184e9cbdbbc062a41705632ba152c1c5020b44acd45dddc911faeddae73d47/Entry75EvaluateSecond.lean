import Q484.JointCrystal.Entry75SecondForm
namespace Q484.JointCrystal
open Q484.Crystal
set_option maxHeartbeats 1600000
theorem entry75EvaluateSecond {F : Type} [Field F] [CharZero F] [Algebra F ℂ]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (t : F) (hol : pdPull u (transportGenericForm E.toAffine (1,0)) =
      t • transportGenericForm E.toAffine (1,0))
    (R : KaehlerDifferential F E.toAffine.FunctionField → ℂ → Prop)
    (V : E.toAffine.FunctionField → ℂ → Prop)
    (sm : ∀ (c : F) x a, R x a → R (c • x) (algebraMap F ℂ c * a))
    (mul : ∀ c a x b, V c a → R x b → R (c • x) (a*b))
    (neg : ∀ c a, V c a → V (-c) (-a))
    (hw : R (transportGenericForm E.toAffine (1,0)) 1)
    (x y : ℂ)
    (hx : V (traceGenericX E.toAffine + algebraMap F E.toAffine.FunctionField (E.b₂/12)) x)
    (hy : V (u (traceGenericX E.toAffine + algebraMap F E.toAffine.FunctionField (E.b₂/12))) y) :
    R (transportGenericForm E.toAffine (-(E.b₂/12),1)) (-x) ∧
    R (pdPull u (transportGenericForm E.toAffine (-(E.b₂/12),1))) (-(algebraMap F ℂ t)*y) := by
  rw [entry75SecondForm E,pdPull_smul,hol,map_neg]
  constructor
  · simpa only [mul_one] using mul _ _ _ _ (neg _ _ hx) hw
  · have h := mul _ _ _ _ (neg _ _ hy) (sm t _ _ hw)
    rw [mul_one,neg_mul,mul_comm y,← neg_mul] at h
    exact h
#print axioms entry75EvaluateSecond
end Q484.JointCrystal
