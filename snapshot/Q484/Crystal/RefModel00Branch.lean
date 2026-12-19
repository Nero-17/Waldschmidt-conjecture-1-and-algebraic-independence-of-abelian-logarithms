import Mathlib.CategoryTheory.Sums.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Functor.Const

open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
universe u v w t
variable {C : Type u} [Category.{v} C] {X : Type w} [Category.{t} X]
    (d : Cᵒᵖ ⥤ X) (p : X)

def refModel00Branch : (C ⊕ Discrete Unit)ᵒᵖ ⥤ X :=
  (d.rightOp.sum' ((Functor.const (Discrete Unit)).obj (Opposite.op p))).leftOp

@[simp] theorem refModel00Branch_left (c : C) :
    (refModel00Branch d p).obj (Opposite.op (Sum.inl c)) = d.obj (Opposite.op c) := rfl

@[simp] theorem refModel00Branch_right (i : Discrete Unit) :
    (refModel00Branch d p).obj (Opposite.op (Sum.inr i)) = p := rfl

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem refModel00Branch_map {a b : C} (f : a ⟶ b) :
    (refModel00Branch d p).map ((CategoryTheory.Sum.inl_ C (Discrete Unit)).map f).op =
      d.map f.op := rfl

#print axioms refModel00Branch_left
#print axioms refModel00Branch_right
#print axioms refModel00Branch_map
end
end Q484.Crystal.NeroFirstCopy
