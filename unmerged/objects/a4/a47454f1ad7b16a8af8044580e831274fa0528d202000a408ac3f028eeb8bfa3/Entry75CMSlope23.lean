import Mathlib

namespace Q484.JointCrystal
open WeierstrassCurve.Affine
open scoped Classical

theorem entry75CMSlope23 (W : WeierstrassCurve ℂ)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₄ : W.a₄ = 0)
    (u : ℂ) (hu : u^2 + u + 1 = 0) (x₁ x₂ y₁ y₂ : ℂ) :
    W.toAffine.slope (u*x₁) (u*x₂) y₁ y₂ = u^2 * W.toAffine.slope x₁ x₂ y₁ y₂ := by
  have h3 : u^2 * u = 1 := by linear_combination (u - 1) * hu
  have h0 : u ≠ 0 := by
    intro h
    rw [h,mul_zero] at h3
    exact zero_ne_one h3
  have hinv : u⁻¹ = u^2 := (eq_inv_of_mul_eq_one_left h3).symm
  have h₁' : W.toAffine.a₁ = 0 := h₁
  have h₂' : W.toAffine.a₂ = 0 := h₂
  have h₄' : W.toAffine.a₄ = 0 := h₄
  by_cases hx : x₁ = x₂
  · subst x₂
    simp only [WeierstrassCurve.Affine.slope,if_true,negY,h₁',h₂',h₄',zero_mul,mul_zero,sub_zero,add_zero]
    split
    · rw [mul_zero]
    · ring
  · have hx' : u*x₁ ≠ u*x₂ := fun h => hx (mul_left_cancel₀ h0 h)
    rw [slope_of_X_ne hx',slope_of_X_ne hx,← mul_sub,div_eq_mul_inv,mul_inv_rev,hinv,
      div_eq_mul_inv]
    ring

#print axioms entry75CMSlope23
end Q484.JointCrystal

