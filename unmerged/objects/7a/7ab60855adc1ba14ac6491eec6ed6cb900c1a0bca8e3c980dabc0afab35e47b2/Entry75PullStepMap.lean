import Q484.Crystal.TraceRatAdd
import Q484.Crystal.TraceTwoAuto

namespace Q484.JointCrystal
open Q484.Crystal
variable {k : Type*} [Field k] [CharZero k] [DecidableEq k] [IsAlgClosed k]
set_option maxHeartbeats 2000000

theorem entry75PullStepSame (E : WeierstrassCurve k) [E.IsElliptic]
    (a : AddMonoid.End E.toAffine.Point) (ns : ∀ n : ℤ, ∃ x, a x ≠ n • x)
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (n : ℤ) (u : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (hu : tracePullEval A (a - n • 1) u) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ v : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField,
      tracePullEval A (a - (n+s) • 1) v := by
  obtain ⟨P,Q,_,he⟩ := trace_formula_exists A _ u hu
  have hr : TraceRationalMap (a - n • 1) := ⟨P,Q,he⟩
  have two := trace_two_surjective_auto E.toAffine
  have hstep : TraceRationalMap (-(s • (1 : AddMonoid.End E.toAffine.Point))) := by
    rcases hs with rfl | rfl
    · rw [one_smul]
      exact trace_rational_neg _ (trace_rational_one _) two
    · rw [neg_smul, one_smul, neg_neg]
      exact trace_rational_one _
  have rat : TraceRationalMap (a - (n+s) • 1) := by
    have eq : a - (n+s) • 1 = (a - n • 1) + -(s • 1) := by
      apply AddMonoidHom.ext
      intro x
      change a x - (n+s) • x = (a x - n • x) + -(s • x)
      rw [add_smul]
      abel
    apply (congrArg (fun b : AddMonoid.End E.toAffine.Point => TraceRationalMap b) eq).mpr
    exact trace_rational_add _ _ hr hstep two
  have nz : a - (n+s) • 1 ≠ 0 := by
    intro h
    obtain ⟨x,hx⟩ := ns (n+s)
    apply hx
    rw [sub_eq_zero.mp h]
    simp
  haveI := trace_rational_finite _ rat nz two
  exact (trace_rational_map_iff A A _).mp rat

theorem entry75PullStepMap (E : WeierstrassCurve k) [E.IsElliptic]
    (a : AddMonoid.End E.toAffine.Point) (ns : ∀ n : ℤ, ∃ x, a x ≠ n • x)
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (n : ℤ) (u : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (hu : tracePullEval A (a - n • 1) u) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ (B : TraceAtlas E.toAffine) (v : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField),
      tracePullEval B (a - (n+s) • 1) v :=
  ⟨A,entry75PullStepSame E a ns A n u hu s hs⟩

#print axioms entry75PullStepMap
end Q484.JointCrystal


