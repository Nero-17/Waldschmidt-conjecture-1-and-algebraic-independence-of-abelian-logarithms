import Mathlib

namespace Q484.Height.ChordLine

variable {K : Type*} [Field K]

def cubic (g₂ g₃ x : K) := x^3 - g₂*x/4 - g₃/4

def slope (x y t v : K) := (y-v)/(x-t)

theorem opposite (x y t v : K) :
    slope x y t v + slope x y t (-v) = 2*y/(x-t) := by
  unfold slope
  rw [← add_div]
  ring

theorem product (a b x y t u r : K) (ht : x ≠ t) (hr : x ≠ r)
    (h : y^2 - (a*x+b)^2 = (x-t)*(x-u)*(x-r)) :
    (a + slope x y r (-(a*r+b))) * (slope x y t (a*t+b) - a) = x-u := by
  unfold slope
  have h₁ := sub_ne_zero.mpr ht
  have h₂ := sub_ne_zero.mpr hr
  field_simp
  linear_combination h

variable [CharZero K]

theorem identity (g₂ g₃ a b x y t u r : K) (ht : x ≠ t) (hu : x ≠ u) (hr : x ≠ r)
    (hy : y^2 = cubic g₂ g₃ x)
    (h : ∀ z, cubic g₂ g₃ z - (a*z+b)^2 = (z-t)*(z-u)*(z-r)) :
    (a + slope x y r (-(a*r+b))) *
      (slope x y t (a*t+b) + slope x y u (a*u+b) - slope x y r (-(a*r+b)) - a) =
      2*x+r - slope x y r (-(a*r+b))^2 := by
  have hs : a^2 = t+u+r := by
    apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
    unfold cubic at h
    linear_combination -h 1 - h (-1) + 2 * h 0
  have h₁ := product a b x y t u r ht hr (by rw [hy, h])
  have h₂ := product a b x y u t r hu hr (by rw [hy, h, mul_comm (x-t) (x-u)])
  linear_combination h₁ + h₂ + hs

theorem factor (g₂ g₃ a b t u r : K)
    (ht : cubic g₂ g₃ t = (a*t+b)^2) (hu : cubic g₂ g₃ u = (a*u+b)^2)
    (hs : a^2 = t+u+r) (tan : t = u → 2*a*(a*t+b) = 3*t^2-g₂/4) :
    ∀ x, cubic g₂ g₃ x - (a*x+b)^2 = (x-t)*(x-u)*(x-r) := by
  unfold cubic at ht hu ⊢
  have hc : -g₂/4-2*a*b = t*u+t*r+u*r := by
    by_cases h : t = u
    · subst u
      linear_combination -(tan rfl) + 2*t*hs
    · apply mul_left_cancel₀ (sub_ne_zero.mpr h)
      linear_combination ht - hu + (t^2-u^2)*hs
  intro x
  linear_combination ht - (x^2-t^2)*hs + (x-t)*hc

end Q484.Height.ChordLine
