import Mathlib

namespace Q484.End48
open Polynomial

theorem arithmetic_der {K : Type*} [CommRing K] :
    derivative (X ^ 5 - X ^ 3 - 1 : K[X]) = X ^ 2 * (5 * X ^ 2 - 3) := by
  simp only [map_sub, derivative_one, derivative_X_pow]
  norm_num <;> ring

theorem arithmetic_der_at_root {K : Type*} [Field K] (x : K)
    (hx : x ^ 5 - x ^ 3 - 1 = 0)
    (hd : (derivative (X ^ 5 - X ^ 3 - 1 : K[X])).IsRoot x) :
    5 * x ^ 2 = 3 := by
  have hn : x ≠ 0 := by
    intro h
    simp [h] at hx
  rw [arithmetic_der, Polynomial.IsRoot] at hd
  have he : x ^ 2 * (5 * x ^ 2 - 3) = 0 := by simpa using hd
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn))

theorem arithmetic_bad_characteristic {K : Type*} [Field K] (x : K)
    (hx : x ^ 5 - x ^ 3 - 1 = 0)
    (hd : (derivative (X ^ 5 - X ^ 3 - 1 : K[X])).IsRoot x) :
    (3017 : K) = 0 := by
  have h := arithmetic_der_at_root x hx hd
  have hx' : 6 * x + 25 = 0 := by
    linear_combination (5 * x ^ 3 - 2 * x) * h - 25 * hx
  linear_combination 36 * h + (125 - 30 * x) * hx'

theorem arithmetic_bad_characteristic {K : Type*} [Field K] (x : K)
    (hx : x ^ 5 - x ^ 3 - 1 = 0)
    (hd : (derivative (X ^ 5 - X ^ 3 - 1 : K[X])).IsRoot x) :
    (3017 : K) = 0 := by
  have h := arithmetic_der_at_root x hx hd
  have hx' : 6 * x + 25 = 0 := by
    linear_combination (5 * x ^ 3 - 2 * x) * h - 25 * hx
  linear_combination 36 * h + (125 - 30 * x) * hx'

end Q484.End48
