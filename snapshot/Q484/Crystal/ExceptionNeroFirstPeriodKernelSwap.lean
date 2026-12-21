import Mathlib

namespace Q484.Crystal.NeroFirstCopy

theorem firstPeriodKernelSwap {G : Type*} [AddCommGroup G]
    (u v r : G →+ G) (a : ℤ)
    (uv : ∀ x, v (r x) = r (u x)) (vu : ∀ x, u (r x) = r (v x))
    (left : ∀ x, u x = 0 → a • r (r x) = x)
    (right : ∀ x, v x = 0 → a • r (r x) = x) :
    Nat.card u.ker = Nat.card v.ker := by
  refine Nat.card_congr
    { toFun := fun x => ⟨r x.val,?_⟩
      invFun := fun y => ⟨a • r y.val,?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change v (r x.val) = 0
    rw [uv, show u x.val = 0 from x.property, map_zero]
  · change u (a • r y.val) = 0
    rw [map_zsmul,vu,show v y.val = 0 from y.property,map_zero,smul_zero]
  · intro x
    exact Subtype.ext (left x.val x.property)
  · intro y
    apply Subtype.ext
    change r (a • r y.val) = y.val
    rw [map_zsmul]
    exact right y.val y.property

theorem firstPeriodKernelSwap25 {G : Type*} [AddCommGroup G]
    (u v r : G →+ G)
    (uv : ∀ x, v (r x) = r (u x)) (vu : ∀ x, u (r x) = r (v x))
    (sq : ∀ x, r (r x) = (-3 : ℤ) • x)
    (left : ∀ x, v (u x) = (25 : ℕ) • x)
    (right : ∀ x, u (v x) = (25 : ℕ) • x) :
    Nat.card u.ker = Nat.card v.ker := by
  have fix (x : G) (h : (25 : ℕ) • x = 0) : (8 : ℤ) • r (r x) = x := by
    rw [sq,smul_smul,show (8 : ℤ) * -3 = 1 - ((25 : ℕ) : ℤ) by norm_num,
      sub_smul,one_smul,natCast_zsmul,h,sub_zero]
  exact firstPeriodKernelSwap u v r 8 uv vu
    (fun x hx => fix x (by rw [← left,hx,map_zero]))
    (fun x hx => fix x (by rw [← right,hx,map_zero]))

theorem firstPeriodKernelSwap196 {G : Type*} [AddCommGroup G]
    (u v r : G →+ G)
    (uv : ∀ x, v (r x) = r (u x)) (vu : ∀ x, u (r x) = r (v x))
    (sq : ∀ x, r (r x) = -x) :
    Nat.card u.ker = Nat.card v.ker := by
  exact firstPeriodKernelSwap u v r (-1) uv vu
    (fun x _ => by simp [sq]) (fun x _ => by simp [sq])

#print axioms firstPeriodKernelSwap25
#print axioms firstPeriodKernelSwap196
end Q484.Crystal.NeroFirstCopy
