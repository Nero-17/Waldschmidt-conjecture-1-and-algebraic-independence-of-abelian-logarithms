import Mathlib
namespace Q484.JointCrystal
variable {K : Type*} [Field K]

theorem entry75ChordAlgebra (A B x y u v l w : K)
    (hxy : y^2=x^3+A*x+B) (huv : v^2=u^3+A*u+B) (hxu : x ≠ u)
    (hl : l*(u-x)=v-y) (hw : w=l^2-x-u) :
    2*y*l-(3*x^2+A)=(u-x)*(x-w) ∧
    3*u^2+A-2*v*l=(u-x)*(u-w) := by
  have hs : l*(v+y) = u^2+u*x+x^2+A := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hxu))
    linear_combination (v+y)*hl + huv - hxy
  subst w
  constructor
  · linear_combination hs + l*hl
  · linear_combination -hs + l*hl

theorem entry75ChordCombine (x y u v l w z a b : K)
    (hl : l*(u-x)=v-y) (hz : z= -y-l*(w-x)) :
    2*l*((x-w)*a+(u-w)*b)-2*y*a-2*v*b = 2*z*(a+b) := by
  subst z
  linear_combination 2*b*hl

#print axioms entry75ChordAlgebra
end Q484.JointCrystal
