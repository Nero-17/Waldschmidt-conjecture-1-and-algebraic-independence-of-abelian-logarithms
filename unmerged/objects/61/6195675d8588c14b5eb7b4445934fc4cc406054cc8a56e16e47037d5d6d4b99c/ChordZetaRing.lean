import Mathlib

namespace Q484.HeightDisk
variable {R : Type*} [CommRing R] [IsDomain R]

private theorem chordZetaLeft (x y u v g₂ g₃ m i : R)
    (hx : y^2 = 4*x^3 - g₂*x - g₃) (hu : v^2 = 4*u^3 - g₂*u - g₃)
    (h : x ≠ u) (hm : m*(x-u) = y-v) (hi : 2*i = 1) :
    6*x^2-g₂*i-m*y = 2*(x-(m^2*i^2-x-u))*(x-u) := by
  have ht : (2:R) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hi
    exact zero_ne_one hi
  apply mul_right_cancel₀ (sub_ne_zero.mpr h)
  apply mul_left_cancel₀ ht
  linear_combination hu - hx + (m*(x-u)-y-v)*hm +
    ((2*i+1)*m^2*(x-u)^2-g₂*(x-u))*hi

theorem chordZetaRing (x y u v g₂ g₃ a b m D i : R)
    (hx : y^2 = 4*x^3 - g₂*x - g₃) (hu : v^2 = 4*u^3 - g₂*u - g₃)
    (h : x ≠ u) (hm : m*(x-u) = y-v) (hi : 2*i = 1)
    (hD : D*(x-u) = a*(6*x^2-g₂*i)-b*(6*u^2-g₂*i)-m*(a*y-b*v)) :
    D = 2*(a*x+b*u-(a+b)*(m^2*i^2-x-u)) := by
  have hl := chordZetaLeft x y u v g₂ g₃ m i hx hu h hm hi
  have hr := chordZetaLeft u v x y g₂ g₃ m i hu hx h.symm (by linear_combination -hm) hi
  apply mul_right_cancel₀ (sub_ne_zero.mpr h)
  linear_combination hD + a*hl - b*hr

#print axioms chordZetaRing
end Q484.HeightDisk
