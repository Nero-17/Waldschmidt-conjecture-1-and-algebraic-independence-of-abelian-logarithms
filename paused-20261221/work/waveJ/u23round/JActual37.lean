import Q484.Main.SurfaceWeierstrass
namespace Q484.Curve

theorem actual37_coordinates {K : Type} [Field K]
    (i : K) (hi : i ^ 2 = -1) (P : Fin 3 → K)
    (h : P 1 ^ 2 * P 2 = P 0 ^ 3 - 25 * P 0 * P 2 ^ 2) :
    let Q : Fin 3 → K := ![-P 0, i * P 1, P 2]
    Q 1 ^ 2 * Q 2 = Q 0 ^ 3 - 25 * Q 0 * Q 2 ^ 2 ∧
      (![-Q 0, i * Q 1, Q 2] : Fin 3 → K) = ![P 0, -P 1, P 2] := by
  constructor
  · change (i * P 1) ^ 2 * P 2 = (-P 0) ^ 3 - 25 * (-P 0) * P 2 ^ 2
    rw [mul_pow, hi, mul_assoc, h]
    ring
  · funext j
    fin_cases j
    · exact neg_neg (P 0)
    · change i * (i * P 1) = -P 1
      rw [← mul_assoc, ← pow_two, hi, neg_one_mul]
    · rfl

theorem actual37_at_point {K : Type} [Field K] [CharZero K]
    (i : K) (hi : i ^ 2 = -1) :
    (i * (75 / 8 : K)) ^ 2 = (-(25 / 4 : K)) ^ 3 - 25 * (-(25 / 4 : K)) := by
  have h := (actual37_coordinates i hi ![25 / 4, 75 / 8, 1] (by
    change (75 / 8 : K) ^ 2 * 1 = (25 / 4 : K) ^ 3 - 25 * (25 / 4 : K) * 1 ^ 2
    norm_num)).1
  change (i * (75 / 8 : K)) ^ 2 * 1 = (-(25 / 4 : K)) ^ 3 - 25 * (-(25 / 4 : K)) * 1 ^ 2 at h
  simpa using h
end Q484.Curve
