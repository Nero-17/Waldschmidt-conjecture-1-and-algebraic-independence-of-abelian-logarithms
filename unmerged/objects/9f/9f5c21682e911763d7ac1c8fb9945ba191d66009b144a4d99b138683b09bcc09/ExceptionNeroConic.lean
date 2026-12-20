import Mathlib
namespace Q484.Crystal

/-- The three products of the two rows in each rational quaternion
frame never give a rational projective point. Common factors and the
individual rational denominators can be absorbed into the coordinates. -/
theorem exceptionNeroConic {K : Type} [Field K] [CharZero K]
    (w x y l : K) (hw : w^2 = -3) (hxy : x ≠ 0 ∨ y ≠ 0)
    (r s t : ℚ)
    (h₀ : x*y = l * (r : K))
    (h₁ : (-4*x+3*y)*(-3*x-4*y) = l * (s : K))
    (h₂ : (-13*x+3*w*y)*(3*w*x-13*y) = l * (t : K)) : False := by
  have e₁ : l * ((s : K)-7*r) = 12*(x^2-y^2) := by
    linear_combination 7*h₀ - h₁
  have e₂ : l * ((t : K)-142*r) = -39*w*(x^2+y^2) := by
    linear_combination 142*h₀ - h₂ + 9*x*y*hw
  have nz : x*y ≠ 0 ∨ x^2-y^2 ≠ 0 := by
    by_contra! h
    rcases mul_eq_zero.mp h.1 with hx | hy
    · have h' := h.2
      simp [hx] at h'
      exact hxy.elim (fun a => a hx) (fun b => b h')
    · have h' := h.2
      simp [hy] at h'
      exact hxy.elim (fun a => a h') (fun b => b hy)
  have hl : l ≠ 0 := by
    intro h
    rw [h,zero_mul] at h₀ e₁
    exact nz.elim (fun a => a h₀) (fun b => (mul_ne_zero (by norm_num : (12:K) ≠ 0) b) e₁.symm)
  have eq : (3:K)*39^2*((s:K)-7*r)^2 + 12^2*((t:K)-142*r)^2 +
      12*12^2*39^2*(r:K)^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hl)
    rw [mul_zero]
    calc
      _ = 3*39^2*(l*((s:K)-7*r))^2 + 12^2*(l*((t:K)-142*r))^2 +
          12*12^2*39^2*(l*(r:K))^2 := by ring
      _ = 0 := by
        rw [e₁,e₂,← h₀]
        linear_combination 12^2*39^2*(x^2+y^2)^2*hw
  have rat : (3:ℚ)*39^2*(s-7*r)^2 + 12^2*(t-142*r)^2 +
      12*12^2*39^2*r^2 = 0 := by exact_mod_cast eq
  have hr : r = 0 := by nlinarith [sq_nonneg (s-7*r),sq_nonneg (t-142*r)]
  have hs : s = 0 := by subst r; norm_num at rat; nlinarith [sq_nonneg t]
  rw [hr,Rat.cast_zero,mul_zero] at h₀
  rw [hr,hs,Rat.cast_zero,mul_zero,sub_zero,mul_zero] at e₁
  exact nz.elim (fun a => a h₀) (fun b => (mul_ne_zero (by norm_num : (12:K) ≠ 0) b) e₁.symm)

#print axioms exceptionNeroConic
end Q484.Crystal
