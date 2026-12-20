import Q484.JointCrystal.Entry75CMFunction23
import Q484.JointCrystal.Entry75CMSlope23

namespace Q484.JointCrystal
open WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2200000
theorem entry75CMEnd23 (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₄ : W.a₄ = 0)
    (u : ℂ) (hu : u^2 + u + 1 = 0) :
    ∃ fc : AddMonoid.End W.toAffine.Point,
      ∀ x y (h : W.toAffine.Nonsingular x y),
        ∃ h', fc (.some x y h) = .some (u*x) y h' := by
  let f := entry75CMFunction23 W h₁ h₂ h₄ u hu
  have h0 : f 0 = 0 := rfl
  have cube : u^3 = 1 := by linear_combination (u-1)*hu
  have nz : u ≠ 0 := by intro h; simp [h] at hu
  have neg (x y : ℂ) : W.toAffine.negY (u*x) y = W.toAffine.negY x y := by
    simp [negY,WeierstrassCurve.toAffine,h₁]
  have hx (x z m : ℂ) : u * W.toAffine.addX x z m =
      W.toAffine.addX (u*x) (u*z) (u^2*m) := by
    simp only [addX,WeierstrassCurve.toAffine,h₁,h₂]
    linear_combination -u*m^2*cube
  have hy (x z y m : ℂ) : W.toAffine.addY x z y m =
      W.toAffine.addY (u*x) (u*z) y (u^2*m) := by
    unfold addY negAddY
    rw [← hx,neg]
    simp only [negY]
    congr 1 <;> first | ring | linear_combination -m*(W.toAffine.addX x z m-x)*cube
  have hadd : ∀ P Q : W.toAffine.Point, f (P+Q) = f P + f Q := by
    intro P Q
    cases P with
    | zero => change f (0+Q) = f 0 + f Q; rw [zero_add,h0,zero_add]
    | some x y h =>
      cases Q with
      | zero => rw [show Point.zero = (0 : W.toAffine.Point) from rfl,add_zero,h0,add_zero]
      | some z t k =>
        obtain ⟨h',a⟩ := entry75CMFunctionAct23 W h₁ h₂ h₄ u hu x y h
        obtain ⟨k',b⟩ := entry75CMFunctionAct23 W h₁ h₂ h₄ u hu z t k
        unfold f
        rw [a,b]
        by_cases he : x = z ∧ y = W.toAffine.negY z t
        · rw [Point.add_of_Y_eq he.1 he.2,Point.add_of_Y_eq (congrArg (u * ·) he.1) (he.2.trans (neg z t).symm)]
          rfl
        · have he' : ¬ (u*x = u*z ∧ y = W.toAffine.negY (u*z) t) :=
            fun H => he ⟨mul_left_cancel₀ nz H.1,H.2.trans (neg z t)⟩
          rw [Point.add_some he,Point.add_some he']
          simp only [entry75CMFunction23,Point.some.injEq]
          rw [entry75CMSlope23 W h₁ h₂ h₄ u hu]
          exact ⟨hx _ _ _,hy _ _ _ _⟩
  exact ⟨⟨⟨f,h0⟩,hadd⟩,entry75CMFunctionAct23 W h₁ h₂ h₄ u hu⟩
#print axioms entry75CMEnd23
end Q484.JointCrystal
