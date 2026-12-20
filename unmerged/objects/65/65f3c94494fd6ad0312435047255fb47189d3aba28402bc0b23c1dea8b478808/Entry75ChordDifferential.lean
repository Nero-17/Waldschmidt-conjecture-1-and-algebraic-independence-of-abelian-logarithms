import Q484.JointCrystal.Entry75ChordAlgebra
namespace Q484.JointCrystal
variable {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (D : Derivation k K K) (A B : K) (hA : D A = 0) (hB : D B = 0)

include hA hB in
theorem entry75ChordTangent (x y : K) (hxy : y^2=x^3+A*x+B) (hy : y ≠ 0) :
    D y = (3*x^2+A)*(D x/(2*y)) := by
  have h := congrArg D hxy
  simp only [pow_succ, pow_zero, one_mul, map_add, Derivation.leibniz,
    smul_eq_mul, hA, hB] at h
  field_simp
  linear_combination h

include hA hB in
theorem entry75ChordDifferential (x y u v : K)
    (hxy : y^2=x^3+A*x+B) (huv : v^2=u^3+A*u+B) (hxu : x ≠ u)
    (hy : y ≠ 0) (hv : v ≠ 0) :
    let l := (v-y)/(u-x)
    let w := l^2-x-u
    let z := -y-l*(w-x)
    D w = 2*z*(D x/(2*y)+D u/(2*v)) ∧
    D l = (x-w)*D x/(2*y)+(u-w)*D u/(2*v) := by
  intro l w z
  have hn := sub_ne_zero.mpr (Ne.symm hxu)
  have hl : l*(u-x)=v-y := div_mul_cancel₀ _ hn
  obtain ⟨hx,hu⟩ := entry75ChordAlgebra A B x y u v l w hxy huv hxu hl rfl
  let a := D x/(2*y)
  let b := D u/(2*v)
  have dx : D x = 2*y*a := (mul_div_cancel₀ _ (show 2*y ≠ 0 by positivity)).symm
  have du : D u = 2*v*b := (mul_div_cancel₀ _ (show 2*v ≠ 0 by positivity)).symm
  have dl : D l = (x-w)*a+(u-w)*b := by
    apply mul_left_cancel₀ hn
    have h := congrArg D hl
    simp only [Derivation.leibniz, map_sub, smul_eq_mul] at h
    have dy : D y = (3*x^2+A)*a := entry75ChordTangent D A B hA hB x y hxy hy
    have dv : D v = (3*u^2+A)*b := entry75ChordTangent D A B hA hB u v huv hv
    rw [dy,dv,dx,du] at h
    linear_combination h + a*hx + b*hu
  constructor
  · have dw : D w = 2*l*D l-D x-D u := by
      dsimp only [w]
      rw [map_sub, map_sub, sq, Derivation.leibniz, smul_eq_mul]
      ring
    rw [dw,dl,dx,du]
    convert entry75ChordCombine x y u v l w z a b hl rfl using 1
    rw [show 2*y*a = D x from dx.symm, show 2*v*b = D u from du.symm]
  · simpa only [a,b,mul_div_assoc] using dl

#print axioms entry75ChordDifferential
end Q484.JointCrystal
