import Mathlib

namespace Q484.Curve

theorem rr00Canonical {D : Type*} [AddCommGroup D] (R : D) (degree : D → ℤ)
    (sections : D → ℕ) (g : ℕ) (hg : 0 < g)
    (deg0 : degree 0 = 0) (constants : sections 0 = 1)
    (positive : ∀ d, 0 < sections d →
      (sections d : ℤ) - sections (R - d) = degree d + 1 - (g : ℤ)) :
    sections R = g ∧ degree R = 2 * (g : ℤ) - 2 := by
  have atZero := positive 0 (by rw [constants]; decide)
  rw [sub_zero, deg0, constants] at atZero
  have genus : sections R = g := by omega
  have atCanonical := positive R (by rw [genus]; exact hg)
  rw [sub_self, constants] at atCanonical
  exact ⟨genus, by omega⟩

end Q484.Curve
