import Mathlib

namespace Q484.Curve

theorem rr00RR {D : Type*} [AddCommGroup D] (R : D) (degree : D → ℤ)
    (sections : D → ℕ) (g : ℕ)
    (subDegree : ∀ d, degree (R - d) = degree R - degree d)
    (canonical : degree R = 2 * (g : ℤ) - 2)
    (weak : ∀ d, degree d + 1 - (g : ℤ) ≤ (sections d : ℤ))
    (effective : ∀ d, 0 < sections d →
      (sections d : ℤ) - sections (R - d) = degree d + 1 - (g : ℤ)) :
    ∀ d, (sections d : ℤ) - sections (R - d) = degree d + 1 - (g : ℤ) := by
  intro d
  by_cases h : 0 < sections d
  · exact effective d h
  have hd := subDegree d
  by_cases k : 0 < sections (R - d)
  · have dual := effective (R - d) k
    rw [sub_sub_cancel] at dual
    omega
  have left := weak d
  have right := weak (R - d)
  omega

end Q484.Curve
