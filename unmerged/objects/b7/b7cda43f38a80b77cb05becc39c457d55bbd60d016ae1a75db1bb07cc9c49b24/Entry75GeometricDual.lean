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
  Module.finrank U U

theorem entry75PullDegreeId : entry75PullDegree E (AlgHom.id k U) = 1 := by
  exact Module.finrank_self U

variable [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (R : Subring (AddMonoid.End E.toAffine.Point))
    (D : ↥R →+ ↥R)
    (comp : ∀ (a : ↥R) (u : U →ₐ[k] U), tracePullEval A a.val u →
      ∀ P : E.toAffine.Point, (D a).val (a.val P) = entry75PullDegree E u • P)
include comp

theorem entry75GeometricDualOne : D 1 = 1 := by
  have hid : tracePullEval A (1 : ↥R).val (AlgHom.id k U) := by
    unfold tracePullEval
    filter_upwards [trace_atlas_eval A] with P hP
    exact hP
  apply Subtype.ext
  change (D 1).val = (1 : AddMonoid.End E.toAffine.Point)
  apply AddMonoidHom.ext
  intro P
  have eq := comp 1 (AlgHom.id k U) hid P
  rw [entry75PullDegreeId, one_smul] at eq
  exact eq

variable (mem : ∀ x, x ∈ R ↔ TraceRationalMap x)
include mem

theorem entry75GeometricDual (β : AddMonoid.End E.toAffine.Point) (rat : TraceRationalMap β)
    (ns : ∀ n : ℤ, ∃ P, β P ≠ n • P) :
    ∃ (δ : AddMonoid.End E.toAffine.Point) (u v : U →ₐ[k] U),
      TraceRationalMap δ ∧ TraceRationalMap ((1 : AddMonoid.End E.toAffine.Point) - δ) ∧
      tracePullEval A β u ∧ tracePullEval A ((1 : AddMonoid.End E.toAffine.Point) - β) v ∧
      (∀ P, δ (β P) = entry75PullDegree E u • P) ∧
      (∀ P, ((1 : AddMonoid.End E.toAffine.Point) - δ) (((1 : AddMonoid.End E.toAffine.Point) - β) P) = entry75PullDegree E v • P) := by
  let a : ↥R := ⟨β,(mem β).mpr rat⟩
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
  have diff : TraceRationalMap ((1 : AddMonoid.End E.toAffine.Point) - β) := (mem _).mp (1 - a : ↥R).property
  have two := trace_two_surjective_auto E.toAffine
  haveI := trace_rational_finite β rat nz two
  haveI := trace_rational_finite ((1 : AddMonoid.End E.toAffine.Point) - β) diff nd two
  obtain ⟨u,hu⟩ := (trace_rational_map_iff A A β).mp rat
  obtain ⟨v,hv⟩ := (trace_rational_map_iff A A ((1 : AddMonoid.End E.toAffine.Point) - β)).mp diff
  refine ⟨(D a).val,u,v,(mem _).mp (D a).property,(mem _).mp (1 - D a : ↥R).property,hu,hv,comp a u hu,?_⟩
  have eq := comp (1-a) v hv
  rw [map_sub, entry75GeometricDualOne E A R D comp] at eq
  exact eq

theorem entry75GeometricDualOfPull (β : AddMonoid.End E.toAffine.Point)
    (u v : U →ₐ[k] U) (hu : tracePullEval A β u) (hv : tracePullEval A ((1 : AddMonoid.End E.toAffine.Point)-β) v)
    (d b : ℕ) (hd : entry75PullDegree E u = d) (hb : entry75PullDegree E v = b) :
    ∃ δ : AddMonoid.End E.toAffine.Point, TraceRationalMap δ ∧ TraceRationalMap ((1 : AddMonoid.End E.toAffine.Point)-δ) ∧
      (∀ P, δ (β P) = d • P) ∧ (∀ P, ((1 : AddMonoid.End E.toAffine.Point)-δ) (((1 : AddMonoid.End E.toAffine.Point)-β) P) = b • P) := by
  obtain ⟨P,Q,_,he⟩ := trace_formula_exists A β u hu
  let a : ↥R := ⟨β,(mem _).mpr ⟨P,Q,he⟩⟩
  have eq := comp (1-a) v hv
  rw [map_sub, entry75GeometricDualOne E A R D comp, hb] at eq
  have first := comp a u hu
  rw [hd] at first
  exact ⟨(D a).val,(mem _).mp (D a).property,(mem _).mp (1 - D a : ↥R).property,first,eq⟩

#print axioms entry75GeometricDualOfPull
#print axioms entry75GeometricDual
end Q484.JointCrystal






