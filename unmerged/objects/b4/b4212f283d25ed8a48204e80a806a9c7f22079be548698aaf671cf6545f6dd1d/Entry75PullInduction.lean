import Q484.JointCrystal.Entry75Difference

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull KaehlerDifferential
variable {k : Type*} [Field k] [CharZero k] [DecidableEq k]
set_option maxHeartbeats 2300000

def Entry75PullStep (E : WeierstrassCurve k) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point) : Prop :=
  ∀ [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (n : ℤ) (u : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField),
    tracePullEval A (a - n • 1) u → ∀ s : ℤ, s = 1 ∨ s = -1 →
    ∃ (B : TraceAtlas E.toAffine) (v : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField),
      tracePullEval B (a - (n+s) • 1) v ∧
      ∀ p : k × k, ∃ x, pdPull v (transportGenericForm E.toAffine p) -
        (pdPull u (transportGenericForm E.toAffine p) - s • transportGenericForm E.toAffine p) =
          D k E.toAffine.FunctionField x

theorem entry75PullInduction (E : WeierstrassCurve k) [E.IsElliptic]
    (a : AddMonoid.End E.toAffine.Point) (step : Entry75PullStep E a) :
    Entry75PullDiff E a := by
  intro inst A u ha
  let R (n : ℤ) := ∃ (B : TraceAtlas E.toAffine)
      (v : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField),
      tracePullEval B (a - n • 1) v ∧
      ∀ p : k × k, ∃ x, pdPull v (transportGenericForm E.toAffine p) -
        (pdPull u (transportGenericForm E.toAffine p) - n • transportGenericForm E.toAffine p) =
          D k E.toAffine.FunctionField x
  have base : R 0 := by
    have identity : a - (0 : ℤ) • (1 : AddMonoid.End E.toAffine.Point) = a := by
      ext P
      simp
    refine ⟨A,u,by rw [identity]; exact ha,fun p => ⟨0,by simp⟩⟩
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
  intro n
  obtain ⟨_,v,_,h⟩ := all n
  exact ⟨v,h⟩

#print axioms entry75PullInduction
end Q484.JointCrystal
