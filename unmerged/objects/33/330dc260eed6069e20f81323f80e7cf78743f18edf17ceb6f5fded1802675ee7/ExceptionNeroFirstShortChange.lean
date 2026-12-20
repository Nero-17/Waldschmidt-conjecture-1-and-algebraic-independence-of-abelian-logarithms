import Mathlib

namespace Q484.Crystal

variable {K : Type*} [Field K]

/-- Pullback on coefficients of dX, with both bases written as columns. -/
theorem neroFirstShortChange (a r s t b c X Y : K) (ha : a ≠ 0) :
    let D := 2 * Y + ((b + 2*s) / a) * X + (c + b*r + 2*t) / a^3
    let x := a^2 * X + r
    let y := a^3 * Y + s*a^2*X + t
    let w := a^2 / (2*y + b*x + c)
    w = a⁻¹ * (1/D) ∧
    -x*w = (-r/a)*(1/D) + a*(-X*(1/D)) ∧
    a⁻¹*a - 0*(-r/a) = 1 := by
  intro D x y w
  have hd : 2*y + b*x + c = a^3 * D := by
    dsimp only [x,y,D]
    field_simp
    <;> ring
  have hw : w = a⁻¹ * (1/D) := by
    dsimp only [w]
    rw [hd, div_eq_mul_inv, mul_inv_rev, one_div]
    rw [← inv_pow]
    linear_combination (a * a⁻¹ + 1) * a⁻¹ * D⁻¹ * (mul_inv_cancel₀ ha)
  refine ⟨hw, ?_, by simp [ha]⟩
  rw [hw, div_eq_mul_inv (-r)]
  dsimp only [x]
  linear_combination -a * X * (1/D) * (mul_inv_cancel₀ ha)

theorem neroFirstShortReference (π X Y : K) (hπ : π ≠ 0) :
    let w := π^2 / (2*(π^3 * Y))
    w = π⁻¹ * (1/(2*Y)) ∧
    -(π^2 * X - 1)*w = π⁻¹*(1/(2*Y)) + π*(-X*(1/(2*Y))) ∧
    π⁻¹*π - 0*π⁻¹ = 1 := by
  simpa [sub_eq_add_neg] using neroFirstShortChange π (-1) 0 0 0 0 X Y hπ

#print axioms neroFirstShortChange
#print axioms neroFirstShortReference
end Q484.Crystal
