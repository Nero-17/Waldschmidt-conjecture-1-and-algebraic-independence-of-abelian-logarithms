import Mathlib

namespace Q484.End48

theorem kerPerm {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    (T : V ≃ₗ[ZMod 2] V) (hT : T ^ 5 = 1) (p : V →ₗ[ZMod 2] W)
    (h : ∀ x, p x = 0 → p (T x) = 0) (fix : ∀ x, T x = x ↔ x = 0) :
    ∃ f : Equiv.Perm (LinearMap.ker p), f ^ 5 = 1 ∧ ∀ x, f x = x ↔ x = 0 := by
  let g : LinearMap.ker p → LinearMap.ker p := fun x => ⟨T x.val, h x.val x.property⟩
  have hg (x : LinearMap.ker p) : g (g (g (g (g x)))) = x := by
    apply Subtype.ext
    change (T ^ 5) x.val = x.val
    rw [hT]
    rfl
  let f : Equiv.Perm (LinearMap.ker p) :=
    { toFun := g
      invFun := fun x => g (g (g (g x)))
      left_inv := hg
      right_inv := hg }
  refine ⟨f, ?_, ?_⟩
  · apply Equiv.ext
    intro x
    exact hg x
  · intro x
    constructor
    · intro hx
      exact Subtype.ext ((fix x.val).mp (congrArg Subtype.val hx))
    · rintro rfl
      exact Subtype.ext ((fix (0 : V)).mpr rfl)

end Q484.End48
