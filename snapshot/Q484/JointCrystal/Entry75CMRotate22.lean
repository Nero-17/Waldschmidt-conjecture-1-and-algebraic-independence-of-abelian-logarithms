import Q484.Crystal.TracePeriodPrimitive

namespace Q484.JointCrystal
open Q484.Crystal

theorem entry75CMRotate22 (P : PeriodPair) (u : ℂ) (hu : u^2 + u + 1 = 0)
    (stable : ∀ z ∈ P.lattice, u*z ∈ P.lattice) (z : ℂ) :
    tracePeriodZeta P (u*z) = u^2 * tracePeriodZeta P z := by
  have cube : u^3 = 1 := by linear_combination (u-1)*hu
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  have hi : u⁻¹ = u^2 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination cube
  let e : P.lattice ≃ P.lattice :=
    { toFun := fun w => ⟨u*w.val, stable _ w.property⟩
      invFun := fun w => ⟨u*(u*w.val),stable _ (stable _ w.property)⟩
      left_inv := by
        intro w
        apply Subtype.ext
        change u*(u*(u*w.val)) = w.val
        linear_combination w.val*cube
      right_inv := by
        intro w
        apply Subtype.ext
        change u*(u*(u*w.val)) = w.val
        linear_combination w.val*cube }
  unfold tracePeriodZeta
  rw [mul_neg,← e.tsum_eq,← tsum_mul_left]
  apply congrArg Neg.neg
  refine tsum_congr fun w => ?_
  change traceNegativeZetaTerm (u*w.val) (u*z) = u^2 * traceNegativeZetaTerm w.val z
  unfold traceNegativeZetaTerm
  rw [← mul_sub,mul_inv_rev,mul_inv_rev,mul_pow,div_eq_mul_inv,div_eq_mul_inv,
    mul_inv_rev,← inv_pow u 2,hi]
  linear_combination -(u^2*z*(w.val^2)⁻¹)*cube

#print axioms entry75CMRotate22
end Q484.JointCrystal
