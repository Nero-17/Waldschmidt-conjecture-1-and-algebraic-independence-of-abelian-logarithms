import Q484.JointCrystal.Entry75QuasiDerivative
import Q484.JointCrystal.Entry75QuasiFirst
namespace Q484.JointCrystal
open Q484.Crystal KaehlerDifferential
set_option maxHeartbeats 2100000
theorem entry75Differential
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [Algebra F ℂ]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (G : Module.End F (transportH1 E)) (act : transportCohomRealizes E E u G)
    (A : Matrix (Fin 2) (Fin 2) F)
    (eq : A = traceGauge (-(E.b₂/12)) * transportCohomMatrix E E G * traceGauge (E.b₂/12))
    (t : F) (hol : pdPull u (transportGenericForm E.toAffine (1,0)) =
      t • transportGenericForm E.toAffine (1,0))
    {C : Type} [AddCommGroup C] (exp : ℂ →+ C) (ζ X : ℂ → ℂ)
    (dz : ∀ z, exp z ≠ 0 → HasDerivAt ζ (-X z) z)
    (eval : E.toAffine.FunctionField → C → ℂ)
    (regular : ∀ z, exp z ≠ 0 → exp (algebraMap F ℂ t * z) ≠ 0 →
      ∃ R : KaehlerDifferential F E.toAffine.FunctionField → ℂ → Prop,
        (∀ x y a b, R x a → R y b → R (x - y) (a - b)) ∧
        (∀ x y a b, R x a → R y b → R (x + y) (a + b)) ∧
        (∀ (c : F) x a, R x a → R (c • x) (algebraMap F ℂ c * a)) ∧
        (∀ x a, R (D F E.toAffine.FunctionField x) a →
          HasDerivAt (fun w => eval x (exp w)) a z) ∧
        R (transportGenericForm E.toAffine (1,0)) 1 ∧
        R (transportGenericForm E.toAffine (-(E.b₂/12),1)) (-X z) ∧
        R (pdPull u (transportGenericForm E.toAffine (-(E.b₂/12),1)))
          (-(algebraMap F ℂ t) * X (algebraMap F ℂ t * z))) :
    A 0 1 = 0 ∧ A 0 0 = t ∧ ∃ r : C → ℂ,
      ∀ z, exp z ≠ 0 → exp (algebraMap F ℂ (A 0 0)*z) ≠ 0 →
        HasDerivAt (fun w => ζ (algebraMap F ℂ (A 0 0)*w) -
          (algebraMap F ℂ (A 1 0)*w + algebraMap F ℂ (A 1 1)*ζ w) - r (exp w)) 0 z := by
  obtain ⟨ha,hb⟩ := entry75QuasiFirst E u G act A eq t hol
  obtain ⟨x,hx⟩ := entry75ShortExact E u G act A eq
  refine ⟨ha,hb,eval x,?_⟩
  rw [hb]
  intro z hz htz
  obtain ⟨R,sub,add,sm,der,hw,he,hp⟩ := regular z hz htz
  have val := sub _ _ _ _ hp (add _ _ _ _ (sm (A 1 0) _ _ hw) (sm (A 1 1) _ _ he))
  rw [hx] at val
  have d := (((dz _ htz).comp z ((hasDerivAt_id' z).const_mul (algebraMap F ℂ t))).sub
    (((hasDerivAt_id' z).const_mul (algebraMap F ℂ (A 1 0))).add
      ((dz z hz).const_mul (algebraMap F ℂ (A 1 1))))).sub (der x _ val)
  convert d using 1 <;> first | rfl | ring
#print axioms entry75Differential
end Q484.JointCrystal
