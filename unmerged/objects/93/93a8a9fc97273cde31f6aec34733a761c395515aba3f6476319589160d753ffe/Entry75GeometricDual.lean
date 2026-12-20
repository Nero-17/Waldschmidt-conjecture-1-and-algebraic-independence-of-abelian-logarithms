import Q484.Crystal.TraceEndRing
import Q484.Crystal.TraceSurjective

namespace Q484.JointCrystal
open Q484.Crystal
variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] [Infinite k]
    (E : WeierstrassCurve k) [E.IsElliptic]
local notation "U" => E.toAffine.FunctionField
local notation "S" => traceEndRing E.toAffine
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4096

noncomputable def entry75PullDegree (f : U →ₐ[k] U) : ℕ :=
  letI := f.toRingHom.toAlgebra
  letI := Algebra.toModule (R := U) (A := U)
  Module.finrank U U

theorem entry75PullDegree_eq (f : U →ₐ[k] U) :
    entry75PullDegree E f = (letI := f.toRingHom.toAlgebra
                             letI := Algebra.toModule (R := U) (A := U)
                             Module.finrank U U) := rfl

theorem entry75PullDegreeId : entry75PullDegree E (AlgHom.id k U) = 1 := by
  exact Module.finrank_self U

variable [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)


def Entry75DualLaw (dual : AddMonoid.End ↥S) : Prop :=
  ∀ (a : ↥S) (u : U →ₐ[k] U), tracePullEval A a.val u →
    dual a * a = entry75PullDegree E u • (1 : ↥S)


theorem entry75GeometricDualOne (dualMap : AddMonoid.End ↥S) (comp : Entry75DualLaw E A dualMap) : dualMap 1 = 1 := by
  have hid : tracePullEval A (1 : ↥S).val (AlgHom.id k U) := by
    unfold tracePullEval
    filter_upwards [trace_atlas_eval A] with P hP
    exact hP
  have eq := comp 1 (AlgHom.id k U) hid
  rw [entry75PullDegreeId, one_smul, mul_one] at eq
  exact eq




private theorem dualApply {x y : ↥S} {n : ℕ} (eq : x * y = n • (1 : ↥S)) :
    ∀ P : E.toAffine.Point, x.val (y.val P) = n • P := by
  intro P
  exact congrArg (fun z : ↥S => z.val P) eq

theorem entry75GeometricDual (dualMap : AddMonoid.End ↥S) (comp : Entry75DualLaw E A dualMap) (β : AddMonoid.End E.toAffine.Point) (rat : TraceRationalMap β)
    (ns : ∀ n : ℤ, ∃ P, β P ≠ n • P) :
    ∃ (δ : AddMonoid.End E.toAffine.Point) (u v : U →ₐ[k] U),
      TraceRationalMap δ ∧ TraceRationalMap ((1 : AddMonoid.End E.toAffine.Point) - δ) ∧
      tracePullEval A β u ∧ tracePullEval A ((1 : AddMonoid.End E.toAffine.Point) - β) v ∧
      (∀ P, δ (β P) = entry75PullDegree E u • P) ∧
      (∀ P, ((1 : AddMonoid.End E.toAffine.Point) - δ) (((1 : AddMonoid.End E.toAffine.Point) - β) P) = entry75PullDegree E v • P) := by
  let a : ↥S := ⟨β,rat⟩
  have nz : β ≠ 0 := by
    obtain ⟨P,h⟩ := ns 0
    intro hβ
    apply h
    rw [hβ, zero_smul]
    rfl
  have nd : 1 - β ≠ 0 := by
    obtain ⟨P,h⟩ := ns 1
    intro hβ
    apply h
    rw [← sub_eq_zero.mp hβ, one_smul]
    rfl
  have diff : TraceRationalMap ((1 : AddMonoid.End E.toAffine.Point) - β) := (1 - a : ↥S).property
  have two := trace_two_surjective_auto E.toAffine
  haveI := trace_rational_finite β rat nz two
  haveI := trace_rational_finite ((1 : AddMonoid.End E.toAffine.Point) - β) diff nd two
  obtain ⟨u,hu⟩ := (trace_rational_map_iff A A β).mp rat
  obtain ⟨v,hv⟩ := (trace_rational_map_iff A A ((1 : AddMonoid.End E.toAffine.Point) - β)).mp diff
  refine ⟨(dualMap a).val,u,v,(dualMap a).property,(1 - dualMap a : ↥S).property,hu,hv,dualApply E (comp a u hu),?_⟩
  have eq := comp (1-a) v hv
  rw [map_sub, entry75GeometricDualOne E A dualMap comp] at eq
  exact dualApply E eq

theorem entry75GeometricDualOfPull (dualMap : AddMonoid.End ↥S) (comp : Entry75DualLaw E A dualMap) (β : AddMonoid.End E.toAffine.Point)
    (u v : U →ₐ[k] U) (hu : tracePullEval A β u) (hv : tracePullEval A ((1 : AddMonoid.End E.toAffine.Point)-β) v)
    (d b : ℕ) (hd : entry75PullDegree E u = d) (hb : entry75PullDegree E v = b) :
    ∃ δ : AddMonoid.End E.toAffine.Point, TraceRationalMap δ ∧ TraceRationalMap ((1 : AddMonoid.End E.toAffine.Point)-δ) ∧
      (∀ P, δ (β P) = d • P) ∧ (∀ P, ((1 : AddMonoid.End E.toAffine.Point)-δ) (((1 : AddMonoid.End E.toAffine.Point)-β) P) = b • P) := by
  obtain ⟨P,Q,_,he⟩ := trace_formula_exists A β u hu
  let a : ↥S := ⟨β,show TraceRationalMap β from ⟨P,Q,he⟩⟩
  have eq := comp (1-a) v hv
  rw [map_sub, entry75GeometricDualOne E A dualMap comp, hb] at eq
  have first := comp a u hu
  rw [hd] at first
  exact ⟨(dualMap a).val,(dualMap a).property,(1 - dualMap a : ↥S).property,dualApply E first,dualApply E eq⟩

#print axioms entry75GeometricDualOfPull
#print axioms entry75GeometricDual
end Q484.JointCrystal









