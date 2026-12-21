import Mathlib

namespace Q484.JointCrystal

/-- The complex frame on the ordinary chart, manuscript line 1659. -/
noncomputable def complexMarkedFrame (σ : ℂ → ℂ) (s q z t : ℂ) : ℂ :=
  s * (σ (z + q) / (σ z * σ q)) * Complex.exp (-t * q)

/-- On the common chart the vector-extension coordinates cancel from the cocycle.
The origin and inverse-pair charts require the separate rigidification. -/
theorem complexMarkedFrame_cocycle (σ : ℂ → ℂ) (s q z v t u : ℂ)
    (hs : s ≠ 0) (hq : σ q ≠ 0) (hz : σ z ≠ 0) (hv : σ v ≠ 0)
    (hzv : σ (z + v) ≠ 0) (hzq : σ (z + q) ≠ 0) (hvq : σ (v + q) ≠ 0) :
    complexMarkedFrame σ s q (z + v) (t + u) /
        (complexMarkedFrame σ s q z t * complexMarkedFrame σ s q v u) =
      σ (z + v + q) * σ z * σ v * σ q /
        (s * σ (z + v) * σ (z + q) * σ (v + q)) := by
  unfold complexMarkedFrame
  rw [show -(t + u) * q = -t * q + -u * q by ring, Complex.exp_add]
  have ht := Complex.exp_ne_zero (-t * q)
  have hu := Complex.exp_ne_zero (-u * q)
  field_simp
  <;> ring

/-- Multiplication in the marked chart with arbitrary torus multipliers. -/
theorem complexMarkedFrame_translate (σ : ℂ → ℂ) (s q z v t u A D : ℂ)
    (hs : s ≠ 0) (hq : σ q ≠ 0) (hz : σ z ≠ 0) (hv : σ v ≠ 0)
    (hzv : σ (z + v) ≠ 0) (hzq : σ (z + q) ≠ 0) (hvq : σ (v + q) ≠ 0) :
    (A * complexMarkedFrame σ s q z t) * (D * complexMarkedFrame σ s q v u) *
      (σ (z + v + q) * σ z * σ v * σ q /
        (s * σ (z + v) * σ (z + q) * σ (v + q))) =
      (A * D) * complexMarkedFrame σ s q (z + v) (t + u) := by
  rw [← complexMarkedFrame_cocycle σ s q z v t u hs hq hz hv hzv hzq hvq]
  have h : complexMarkedFrame σ s q z t * complexMarkedFrame σ s q v u ≠ 0 := by
    unfold complexMarkedFrame
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero hs (div_ne_zero hzq (mul_ne_zero hz hq)))
        (Complex.exp_ne_zero _))
      (mul_ne_zero (mul_ne_zero hs (div_ne_zero hvq (mul_ne_zero hv hq)))
        (Complex.exp_ne_zero _))
  rw [mul_mul_mul_comm A _ D _, mul_assoc, mul_div_cancel₀ _ h]

end Q484.JointCrystal
