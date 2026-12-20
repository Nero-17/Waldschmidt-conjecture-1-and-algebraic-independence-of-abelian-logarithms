import Q484.JointCrystal.Entry75EvaluateSecond
import Q484.JointCrystal.Entry75GermValue
import Q484.JointCrystal.Entry75EvalLimit
namespace Q484.JointCrystal
open Q484.Crystal Filter Topology
set_option maxHeartbeats 2500000
theorem entry75RegularPoint {F : Type} [Field F] [CharZero F] [Algebra F ℂ]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (t : F) (hol : pdPull u (transportGenericForm E.toAffine (1,0)) =
      t • transportGenericForm E.toAffine (1,0))
    {C : Type} [AddCommGroup C] (exp : ℂ →+ C)
    (ev : E.toAffine.FunctionField → C → ℂ) (z : ℂ)
    (coef : KaehlerDifferential F E.toAffine.FunctionField → ℂ → ℂ)
    (add : ∀ x y, ∀ᶠ w in 𝓝[≠] z, coef (x+y) w = coef x w + coef y w)
    (sub : ∀ x y, ∀ᶠ w in 𝓝[≠] z, coef (x-y) w = coef x w - coef y w)
    (mul : ∀ a : E.toAffine.FunctionField, ∀ x, ∀ᶠ w in 𝓝[≠] z, coef (a • x) w = ev a (exp w) * coef x w)
    (sm : ∀ a : F, ∀ x, ∀ᶠ w in 𝓝[≠] z, coef (a • x) w = algebraMap F ℂ a * coef x w)
    (der : ∀ x, ∀ᶠ w in 𝓝[≠] z, coef (KaehlerDifferential.D F E.toAffine.FunctionField x) w =
      deriv (fun v => ev x (exp v)) w)
    (neg : ∀ x, ∀ᶠ w in 𝓝[≠] z, ev (-x) (exp w) = -ev x (exp w))
    (diff : ∀ x, ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (fun v => ev x (exp v)) w)
    (removable : ∀ x (g : ℂ → ℂ), AnalyticAt ℂ g z →
      (∀ᶠ w in 𝓝[≠] z, HasDerivAt (fun v => ev x (exp v)) (g w) w) →
      ∃ c, HasDerivAt (Function.update (fun v => ev x (exp v)) z c) (g z) z)
    (one : ∀ᶠ w in 𝓝[≠] z, coef (transportGenericForm E.toAffine (1,0)) w = 1)
    (x y : ℂ)
    (hx : entry75GermValue z (fun w => ev (traceGenericX E.toAffine +
      algebraMap F E.toAffine.FunctionField (E.b₂/12)) (exp w)) x)
    (hy : entry75GermValue z (fun w => ev (u (traceGenericX E.toAffine +
      algebraMap F E.toAffine.FunctionField (E.b₂/12))) (exp w)) y) :
    ∃ R : KaehlerDifferential F E.toAffine.FunctionField → ℂ → Prop,
      (∀ x y a b, R x a → R y b → R (x - y) (a - b)) ∧
      (∀ x y a b, R x a → R y b → R (x + y) (a + b)) ∧
      (∀ (c : F) x a, R x a → R (c • x) (algebraMap F ℂ c * a)) ∧
      (∀ x a, R (KaehlerDifferential.D F E.toAffine.FunctionField x) a →
        HasDerivAt (fun w => regularEval exp (ev x) (exp w)) a z) ∧
      R (transportGenericForm E.toAffine (1,0)) 1 ∧
      R (transportGenericForm E.toAffine (-(E.b₂/12),1)) (-x) ∧
      R (pdPull u (transportGenericForm E.toAffine (-(E.b₂/12),1))) (-(algebraMap F ℂ t)*y) := by
  let R := fun d => entry75GermValue z (coef d)
  let V := fun c => entry75GermValue z (fun w => ev c (exp w))
  have hw : R (transportGenericForm E.toAffine (1,0)) 1 := entry75GermValue.of_const one
  have scale : ∀ (c : F) d a, R d a → R (c • d) (algebraMap F ℂ c * a) :=
    fun c d _ h => entry75GermValue.const_mul h (sm c d)
  refine ⟨R,fun d e _ _ h i => entry75GermValue.sub h i (sub d e),
    fun d e _ _ h i => entry75GermValue.add h i (add d e), scale,?_,hw,
    entry75EvaluateSecond E u t hol R V scale
      (fun c _ d _ h i => entry75GermValue.mul h i (mul c d))
      (fun c _ h => entry75GermValue.neg h (neg c)) hw x y hx hy⟩
  intro a b h
  obtain ⟨g,hg,rfl,eq⟩ := h
  apply entry75EvalLimit exp (ev a) _ (diff a)
  apply removable a g hg
  filter_upwards [diff a,der a,eq] with w dw de he
  rw [← he,de]
  exact dw.hasDerivAt
#print axioms entry75RegularPoint
end Q484.JointCrystal
