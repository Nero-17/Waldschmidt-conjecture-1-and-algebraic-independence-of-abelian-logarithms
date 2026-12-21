import Mathlib

namespace Q484.HeightDisk
variable {K : Type*} [Field K] [CharZero K]

theorem chordSquare (g₂ g₃ x y u v : K)
    (h : y^2 = 4*x^3-g₂*x-g₃) (h' : v^2 = 4*u^3-g₂*u-g₃) (hne : x ≠ u) :
    let m := (y-v)/(x-u)
    let X := m^2/4-x-u
    let Y := -y+m*(x-X)
    Y^2 = 4*X^3-g₂*X-g₃ := by
  intro m X Y
  have hm : m*(x-u) = y-v := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  have hs : m*(y+v) = 4*(x^2+x*u+u^2)-g₂ := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination (y+v)*hm + h - h'
  have he : 2*m*y = 4*(x^2+x*u+u^2)-g₂ + m^2*(x-u) := by
    linear_combination hs - m*hm
  have hx : 4*(X+x+u) = m^2 := by unfold X; ring
  unfold Y
  linear_combination h - (x-X)*he + (x-X)*(X-u)*hx

theorem chordLeading (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hne : a^2 ≠ b^2) :
    let x := 1/a^2
    let y := -2/a^3
    let u := 1/b^2
    let v := -2/b^3
    let m := (y-v)/(x-u)
    m^2/4-x-u = 1/(a+b)^2 := by
  intro x y u v m
  have hp : a+b ≠ 0 := by
    intro hz
    apply hne
    linear_combination (a-b)*hz
  have hu : x-u ≠ 0 := by
    unfold x u
    exact sub_ne_zero.mpr (by simpa [one_div] using hne)
  have hm : m = -2*(a^2+a*b+b^2)/(a*b*(a+b)) := by
    apply (div_eq_iff hu).mpr
    unfold x y u v
    field_simp
    <;> ring
  rw [hm]
  unfold x u
  field_simp
  <;> ring

#print axioms chordSquare
#print axioms chordLeading
end Q484.HeightDisk
