import Mathlib

namespace Q484.Signed

/-- Changing the two generators rescales the entire regulator vector by
one unit. The two signed characteristic ideals remain independent. -/
theorem katoStrictUnits31 {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {g h g' h' : R} (hg : Associated g g') (hh : Associated h h')
    (col ξ : Fin 2 → R) (reg A : Fin 2 → S)
    (pt : ∀ i, Associated (col i * g) (ξ i * h))
    (ac : ∀ i, A i * φ h = reg i * φ g) :
    (∀ i, Associated (col i * g') (ξ i * h')) ∧
    ∃ w : Rˣ, (∀ i, (φ (w : R) * A i) * φ h' = reg i * φ g') ∧
      ∀ i, (φ (w : R) * A i) * φ h = φ (w : R) * (reg i * φ g) := by
  obtain ⟨u, rfl⟩ := hg
  obtain ⟨v, rfl⟩ := hh
  constructor
  · intro i
    rw [← mul_assoc, ← mul_assoc]
    exact (show Associated (col i * g) (col i * g * (u : R)) from ⟨u,rfl⟩).symm.trans
      ((pt i).trans ⟨v,rfl⟩)
  refine ⟨u * v⁻¹, ?_, ?_⟩
  · intro i
    have cancel : φ ((v⁻¹ : Rˣ) : R) * φ (v : R) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rw [Units.val_mul, map_mul, map_mul, map_mul]
    calc
      _ = φ (u : R) * (φ ((v⁻¹ : Rˣ) : R) * φ (v : R)) * (A i * φ h) := by ring
      _ = _ := by rw [cancel, ac]; ring
  · intro i
    rw [mul_assoc, ac]

#print axioms katoStrictUnits31
end Q484.Signed
