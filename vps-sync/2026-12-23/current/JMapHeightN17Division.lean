import Mathlib
namespace Q484.Height
open scoped Classical

theorem n17Division {G V : Type} [AddCommGroup G] [AddCommGroup V]
    (N : ℕ) [NeZero N] [Module (ZMod N) V]
    (label : V →+ G) (full : ∀ t : G, N • t = 0 → ∃ v, label v = t)
    (Q R : G) (div : N • Q = N • R) :
    ∃ d : V, label d = Q - R ∧
      ∃ e : (ZMod N × V) ≃ₗ[ZMod N] (ZMod N × V),
      (∀ a v, e (a,v) = (a,v + a • d)) ∧
      (∀ (a : ZMod N) v, a.val • Q + label v = a.val • R + label (e (a,v)).2) ∧
      (∀ v, e (0,v) = (0,v)) := by
  obtain ⟨d,hd⟩ := full (Q - R) (by rw [smul_sub, div, sub_self])
  let e : (ZMod N × V) ≃ₗ[ZMod N] (ZMod N × V) :=
    { toFun := fun x => (x.1,x.2 + x.1 • d)
      invFun := fun y => (y.1,y.2 - y.1 • d)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_add' := by intro x y; ext <;> simp [add_smul] <;> abel
      map_smul' := by intro a x; ext <;> simp [smul_add,mul_smul] }
  refine ⟨d,hd,e,fun _ _ => rfl,?_,?_⟩
  · intro a v
    change a.val • Q + label v = a.val • R + label (v + a • d)
    have h : a • d = a.val • d := by
      rw [← Nat.cast_smul_eq_nsmul (R := ZMod N), ZMod.natCast_zmod_val]
    rw [h,map_add,map_nsmul,hd,smul_sub]
    abel
  · intro v
    change ((0 : ZMod N),v + (0 : ZMod N) • d) = (0,v)
    simp
#print axioms n17Division
end Q484.Height
