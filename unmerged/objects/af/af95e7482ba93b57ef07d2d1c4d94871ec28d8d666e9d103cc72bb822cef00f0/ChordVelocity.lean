import Mathlib

namespace Q484.HeightDisk
variable {K : Type*} [Field K] [CharZero K]

private theorem chordVelocityLeft (x y u v g₂ g₃ : K)
    (hx : y^2 = 4*x^3 - g₂*x - g₃) (hu : v^2 = 4*u^3 - g₂*u - g₃)
    (h : x ≠ u) :
    let m := (y-v)/(x-u)
    let X := m^2/4 - x - u
    m*((6*x^2-g₂/2-m*y)/(x-u))/2-y = -y+m*(x-X) := by
  dsimp only
  have hd := sub_ne_zero.mpr h
  field_simp
  ring_nf
  all_goals trace_state

theorem chordVelocity (x y u v g₂ g₃ a b : K)
    (hx : y^2 = 4*x^3 - g₂*x - g₃) (hu : v^2 = 4*u^3 - g₂*u - g₃)
    (h : x ≠ u) :
    let m := (y-v)/(x-u)
    let X := m^2/4 - x - u
    let Y := -y + m*(x-X)
    let x' := a*y
    let y' := a*(6*x^2-g₂/2)
    let u' := b*v
    let v' := b*(6*u^2-g₂/2)
    let m' := (y'-v'-m*(x'-u'))/(x-u)
    m*m'/2-x'-u' = (a+b)*Y := by
  have hl := chordVelocityLeft x y u v g₂ g₃ hx hu h
  have hr := chordVelocityLeft u v x y g₂ g₃ hu hx h.symm
  dsimp only at hl hr ⊢
  rw [show (v-y)/(u-x) = (y-v)/(x-u) by rw [← neg_sub y v, ← neg_sub x u, neg_div_neg_eq],
    ← neg_sub x u, div_neg] at hr
  have hs := div_mul_cancel₀ (y-v) (sub_ne_zero.mpr h)
  linear_combination a*hl + b*hr - b*hs

#print axioms chordVelocity
end Q484.HeightDisk
