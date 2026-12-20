import Q484.JointCrystal.Entry75PullGeometry

namespace Q484.JointCrystal
open Q484.Crystal KaehlerDifferential
variable {k : Type*} [Field k] [CharZero k] [DecidableEq k] [IsAlgClosed k]
set_option maxHeartbeats 2800000

theorem entry75PullGraph (E : WeierstrassCurve k) [E.IsElliptic]
    (a : AddMonoid.End E.toAffine.Point) (ns : ∀ n : ℤ, ∃ x, a x ≠ n • x)
    [inst : DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (u : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField) (ha : tracePullEval A a u)
    (n : ℤ) :
    ∃ (B : TraceAtlas E.toAffine)
      (v : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField),
      tracePullEval B (a - n • 1) v ∧
      ∀ p : k × k, ∃ x, pdPull v (transportGenericForm E.toAffine p) -
        (pdPull u (transportGenericForm E.toAffine p) - n • transportGenericForm E.toAffine p) =
          D k E.toAffine.FunctionField x := by
  have step := entry75StepGeometry E a ns
  let R (n : ℤ) := ∃ (B : TraceAtlas E.toAffine)
      (v : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField),
      tracePullEval B (a - n • 1) v ∧
      ∀ p : k × k, ∃ x, pdPull v (transportGenericForm E.toAffine p) -
        (pdPull u (transportGenericForm E.toAffine p) - n • transportGenericForm E.toAffine p) =
          D k E.toAffine.FunctionField x
  have base : R 0 := by
    refine ⟨A,u,?_,fun p => ⟨0,by simp⟩⟩
    refine (congrArg (fun b => tracePullEval A b u) ?_).mpr ha
    ext P
    change a P - (0 : ℤ) • P = a P
    simp
  have advance (n s : ℤ) (hs : s = 1 ∨ s = -1) (ih : R n) : R (n+s) := by
    obtain ⟨B,v,hv,h⟩ := ih
    obtain ⟨C,w,hw,hwv⟩ := @step inst B n v hv s hs
    refine ⟨C,w,hw,?_⟩
    intro p
    obtain ⟨x,hx⟩ := h p
    obtain ⟨y,hy⟩ := hwv p
    refine ⟨x+y,?_⟩
    rw [map_add,← hx,← hy,add_smul]
    abel
  have all (n : ℤ) : R n := by
    induction n using Int.induction_on with
    | zero => exact base
    | succ n ih => exact advance _ 1 (Or.inl rfl) ih
    | pred n ih => simpa only [sub_eq_add_neg] using advance _ (-1) (Or.inr rfl) ih
  exact all n

#print axioms entry75PullGraph
end Q484.JointCrystal
