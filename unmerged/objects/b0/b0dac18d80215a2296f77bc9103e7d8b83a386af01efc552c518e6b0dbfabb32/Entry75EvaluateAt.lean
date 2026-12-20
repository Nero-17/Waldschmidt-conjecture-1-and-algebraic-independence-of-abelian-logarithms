import Q484.JointCrystal.Entry75EvaluateSecond

namespace Q484.JointCrystal
open Q484.Crystal
set_option maxHeartbeats 1800000

theorem entry75EvaluateAt {F : Type} [Field F] [CharZero F] [Algebra F ℂ]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (t : F) (hol : pdPull u (transportGenericForm E.toAffine (1,0)) =
      t • transportGenericForm E.toAffine (1,0))
    {C : Type} [AddCommGroup C] (exp : ℂ →+ C) (X : ℂ → ℂ)
    (V : C → E.toAffine.FunctionField → ℂ → Prop)
    (pull : ∀ z, exp z ≠ 0 → exp (algebraMap F ℂ t*z) ≠ 0 →
      ∀ f a, V (exp (algebraMap F ℂ t*z)) f a → V (exp z) (u f) a)
    (coord : ∀ z, exp z ≠ 0 → V (exp z)
      (traceGenericX E.toAffine + algebraMap F E.toAffine.FunctionField (E.b₂/12)) (X z))
    (z : ℂ) (hz : exp z ≠ 0) (htz : exp (algebraMap F ℂ t*z) ≠ 0)
    (R : KaehlerDifferential F E.toAffine.FunctionField → ℂ → Prop)
    (sm : ∀ (c : F) x a, R x a → R (c • x) (algebraMap F ℂ c * a))
    (mul : ∀ c a x b, V (exp z) c a → R x b → R (c • x) (a*b))
    (neg : ∀ c a, V (exp z) c a → V (exp z) (-c) (-a))
    (hw : R (transportGenericForm E.toAffine (1,0)) 1) :
    R (transportGenericForm E.toAffine (-(E.b₂/12),1)) (-X z) ∧
    R (pdPull u (transportGenericForm E.toAffine (-(E.b₂/12),1)))
      (-(algebraMap F ℂ t)*X (algebraMap F ℂ t*z)) :=
  entry75EvaluateSecond E u t hol R (V (exp z)) sm mul neg hw _ _
    (coord z hz) (pull z hz htz _ _ (coord _ htz))

#print axioms entry75EvaluateAt
end Q484.JointCrystal
