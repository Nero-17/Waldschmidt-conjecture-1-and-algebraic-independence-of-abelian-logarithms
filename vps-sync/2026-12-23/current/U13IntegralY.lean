import Mathlib

namespace Q484.Height
open Polynomial

set_option maxHeartbeats 1800000 in
/-- The equation and coprimality are the integer inputs to
actualMarkedParameterUnit_of_coprime, with A = x.num and the same d. -/
theorem u13IntegralY (W : WeierstrassCurve.Affine ℤ) (x y : ℚ)
    (h : (W.map (Int.castRingHom ℚ)).Equation x y)
    (d : ℕ) (hd : x.den = d ^ 2) :
    0 < d ∧ IsCoprime x.num (d : ℤ) ∧
    x = (x.num : ℚ) / (d : ℚ)^2 ∧ IsIntegral ℤ (y * (d : ℚ)^3) ∧
    ∃ B : ℤ, (B : ℚ) = y * (d : ℚ)^3 ∧ y = (B : ℚ) / (d : ℚ)^3 ∧
      B^2 + W.a₁ * x.num * B * (d : ℤ) + W.a₃ * B * (d : ℤ)^3 =
      x.num^3 + W.a₂ * x.num^2 * (d : ℤ)^2 + W.a₄ * x.num * (d : ℤ)^4 +
        W.a₆ * (d : ℤ)^6 := by
  have hpos : 0 < d := Nat.pos_of_ne_zero fun hz =>
    x.den_ne_zero (by rw [hd, hz]; norm_num)
  have hcop : IsCoprime x.num (d : ℤ) := by
    have hc := x.isCoprime_num_den
    rw [hd, Nat.cast_pow] at hc
    exact (IsCoprime.pow_right_iff (by decide : 0 < 2)).mp hc
  have hx : x = (x.num : ℚ) / (d : ℚ)^2 := by
    simpa only [hd, Nat.cast_pow] using x.num_div_den.symm
  have hnum : (x.num : ℚ) = x * (d : ℚ)^2 :=
    ((eq_div_iff (by positivity : (d : ℚ)^2 ≠ 0)).mp hx).symm
  have he := (WeierstrassCurve.Affine.equation_iff x y).mp h
  change y^2 + (W.a₁ : ℚ) * x * y + (W.a₃ : ℚ) * y =
    x^3 + (W.a₂ : ℚ) * x^2 + (W.a₄ : ℚ) * x + (W.a₆ : ℚ) at he
  let z := y * (d : ℚ)^3
  have hz : z^2 + (W.a₁ : ℚ) * x.num * z * d + (W.a₃ : ℚ) * z * (d : ℚ)^3 =
      (x.num : ℚ)^3 + (W.a₂ : ℚ) * (x.num : ℚ)^2 * (d : ℚ)^2 +
      (W.a₄ : ℚ) * x.num * (d : ℚ)^4 + (W.a₆ : ℚ) * (d : ℚ)^6 := by
    unfold z
    rw [hnum]
    linear_combination (d : ℚ)^6 * he
  let b : ℤ := W.a₁ * x.num * d + W.a₃ * (d : ℤ)^3
  let c : ℤ := x.num^3 + W.a₂ * x.num^2 * (d : ℤ)^2 +
    W.a₄ * x.num * (d : ℤ)^4 + W.a₆ * (d : ℤ)^6
  have hi : IsIntegral ℤ z := by
    refine ⟨X^2 + C b * X + C (-c), by monicity!, ?_⟩
    rw [← aeval_def]
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
    change z^2 + (b : ℚ) * z + ((-c : ℤ) : ℚ) = 0
    unfold b c
    push_cast
    linear_combination hz
  obtain ⟨B, hB⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (B : ℚ) = z at hB
  refine ⟨hpos, hcop, hx, hi, B, hB, (eq_div_iff (by positivity : (d : ℚ)^3 ≠ 0)).mpr hB.symm, ?_⟩
  rw [← hB] at hz
  exact_mod_cast hz

#print axioms u13IntegralY
end Q484.Height
