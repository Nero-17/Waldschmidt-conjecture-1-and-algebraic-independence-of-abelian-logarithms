import Mathlib

namespace Q484.Height
open PowerSeries

/-- The regular part of ℘ is ℘ − z⁻². The regular part of ζ is ζ − z⁻¹. -/
theorem u13Zeta {F : Type*} [Field F] [CharZero F]
    (regularWp : PowerSeries F) (h₀ : coeff 0 regularWp = 0)
    (h₁ : coeff 1 regularWp = 0) :
    ∃ regularZeta : PowerSeries F, derivative regularZeta = -regularWp ∧
      (∀ i : ℕ, i < 3 → coeff i regularZeta = 0) ∧
      derivative (X * regularZeta + 1) * X - (X * regularZeta + 1) =
        -(1 + X ^ 2 * regularWp) := by
  let z : PowerSeries F := PowerSeries.mk (fun i => -coeff (i - 1) regularWp / (i : F))
  have hd : derivative z = -regularWp := by
    ext i
    rw [coeff_derivative, map_neg]
    simp only [z, coeff_mk, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    exact div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero i)
  refine ⟨z, hd, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simp [z, h₀, h₁]
  · rw [map_add, derivative_one, Derivation.leibniz, derivative_X, hd]
    simp only [smul_eq_mul]
    ring

end Q484.Height
