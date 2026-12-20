import Mathlib

namespace Q484.JointCrystal

theorem entry75QuasiShift {G : Type*} [AddGroup G] (exp : ℂ →+ G)
    (Λ η : ℤ × ℤ →+ ℂ) (ker : ∀ x, exp (Λ x) = 0)
    (t a b : ℂ) (desc : ∀ x, exp (t * Λ x) = 0)
    (ζ : ℂ → ℂ) (error : G → ℂ)
    (hζ : ∀ z, exp z ≠ 0 → ∀ x, ζ (z + Λ x) = ζ z + η x)
    (he : ∀ z, exp z ≠ 0 → exp (t * z) ≠ 0 → ζ (t * z) = a * z + b * ζ z + error (exp z))
    (z : ℂ) (hz : exp z ≠ 0) (ht : exp (t * z) ≠ 0) :
    ∀ x y, t * Λ x = Λ y → η y = a * Λ x + b * η x := by
  intro x y hxy
  have hx : exp (z + Λ x) = exp z := by rw [map_add,ker,add_zero]
  have htx : exp (t * (z + Λ x)) = exp (t * z) := by rw [mul_add,map_add,desc,add_zero]
  have h := he (z + Λ x) (by rwa [hx]) (by rwa [htx])
  rw [mul_add t,hxy,hζ _ ht,he z hz ht,hζ _ hz,hx] at h
  linear_combination h

#print axioms entry75QuasiShift
end Q484.JointCrystal
