import Mathlib

namespace Q484.Crystal

theorem exceptionSpecialOriginN6 {D : Type*} [Ring D] (ζ J : D)
    (hz : ζ^2 + ζ + 1 = 0) (hj : J * ζ = ζ^2 * J) (hs : J^2 = -1) :
    let d := 2 * ζ + 1
    d^2 = -3 ∧ J * d = -d * J ∧ J^2 = -1 := by
  dsimp only
  refine ⟨?_, ?_, hs⟩
  · calc
      (2 * ζ + 1)^2 = 4 * (ζ^2 + ζ + 1) - 3 := by
        rw [show (3 : D) = 1 + 1 + 1 by norm_num]
        noncomm_ring
      _ = -3 := by rw [hz, mul_zero, zero_sub]
  · calc
      J * (2 * ζ + 1) = 2 * (J * ζ) + J := by noncomm_ring
      _ = 2 * (ζ^2 * J) + J := by rw [hj]
      _ = 2 * (ζ^2 + ζ + 1) * J + -(2 * ζ + 1) * J := by noncomm_ring
      _ = -(2 * ζ + 1) * J := by rw [hz, mul_zero, zero_mul, zero_add]

theorem exceptionSpecialCubicN6 {D : Type*} [Ring D] [NoZeroDivisors D] (ζ J : D)
    (cube : ζ^3 = 1) (ne : ζ ≠ 1) (hj : J * ζ = ζ^2 * J) (hs : J^2 = -1) :
    let d := 2 * ζ + 1
    d^2 = -3 ∧ J * d = -d * J ∧ J^2 = -1 := by
  have h : (ζ - 1) * (ζ^2 + ζ + 1) = 0 := by
    calc
      _ = ζ^3 - 1 := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr cube
  exact exceptionSpecialOriginN6 ζ J ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne)) hj hs

#print axioms exceptionSpecialOriginN6
#print axioms exceptionSpecialCubicN6
end Q484.Crystal

