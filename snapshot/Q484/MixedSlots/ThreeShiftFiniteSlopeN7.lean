import Mathlib

namespace Q484.MixedSlots
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]

theorem threeShiftFiniteSlopeEqN7 (x y u v a₁ a₃ b₂ : K) (hne : x ≠ u) :
    ((2*y+a₁*x+a₃)-(2*v+a₁*u+a₃)) /
      (2*((x+b₂/12)-(u+b₂/12))) = (y-v)/(x-u)+a₁/2 := by
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  have hd := sub_ne_zero.mpr hne
  field_simp
  <;> ring

theorem threeShiftFiniteSlopeN7 (x y u v a₁ a₃ b₂ βX βP βsum : K)
    (hne : x ≠ u) {A B : ℝ} (hy : ‖y‖ ≤ A) (hv : ‖v‖ ≤ A)
    (hi : ‖(x-u)⁻¹‖ ≤ B)
    (law : βsum = βX + βP - ((2*y+a₁*x+a₃)-(2*v+a₁*u+a₃)) /
      (2*((x+b₂/12)-(u+b₂/12)))) :
    ‖(y-v)/(x-u)‖ ≤ A*B ∧
    ‖((2*y+a₁*x+a₃)-(2*v+a₁*u+a₃)) / (2*((x+b₂/12)-(u+b₂/12)))‖ ≤
      max (A*B) ‖a₁/2‖ ∧
    ‖βsum‖ ≤ max (max ‖βX‖ ‖βP‖) (max (A*B) ‖a₁/2‖) ∧
    ‖βsum+a₁/2‖ ≤ max (max ‖βX‖ ‖βP‖) (A*B) := by
  have sub (a b : K) : ‖a-b‖ ≤ max ‖a‖ ‖b‖ := by
    rw [sub_eq_add_neg]
    simpa only [norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)
  have hs : ‖(y-v)/(x-u)‖ ≤ A*B := by
    rw [div_eq_mul_inv,norm_mul]
    exact mul_le_mul ((sub _ _).trans (max_le hy hv)) hi (norm_nonneg _)
      ((norm_nonneg _).trans hy)
  rw [threeShiftFiniteSlopeEqN7 x y u v a₁ a₃ b₂ hne] at law ⊢
  have h := (IsUltrametricDist.norm_add_le_max ((y-v)/(x-u)) (a₁/2)).trans
    (max_le_max hs le_rfl)
  have hb := IsUltrametricDist.norm_add_le_max βX βP
  rw [law]
  refine ⟨hs,h,(sub _ _).trans (max_le_max hb h),?_⟩
  rw [← sub_sub,sub_add_cancel]
  exact (sub _ _).trans (max_le_max hb hs)

#print axioms threeShiftFiniteSlopeN7
end Q484.MixedSlots
