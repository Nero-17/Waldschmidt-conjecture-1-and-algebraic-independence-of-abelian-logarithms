import Q484.OnePlaceFull.SingleWeightedGrid

namespace Q484.OnePlaceFull

set_option maxRecDepth 8192

/-- The exponents are fixed before choosing the sampling exponent. The
    original node count is retained, so all operators use the same labels. -/
theorem n3_grid_degree_of_powers {U m ℓ d₁ size : ℕ}
    {scale radius a b c : ℝ} (hr : 1 ≤ radius) (hs : 0 ≤ scale)
    (hu : (U : ℝ) ≤ radius ^ a)
    (hd : ((m : ℝ) * ℓ + 2) * d₁ ≤ scale * radius ^ b)
    (hc : a * 100 + b ≤ c) (hn : scale * radius ^ c < (size : ℝ)) :
    U ^ 100 * ((m * ℓ + 2) * d₁) < size := by
  have hr' : 0 < radius := lt_of_lt_of_le zero_lt_one hr
  have h : (U : ℝ) ^ (100 : ℕ) * (((m : ℝ) * ℓ + 2) * d₁) < (size : ℝ) := by
    calc
      _ ≤ (radius ^ a) ^ (100 : ℕ) * (scale * radius ^ b) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hu 100) hd
          (by positivity) (by positivity)
      _ = scale * radius ^ (a * 100 + b) := by
        rw [Real.rpow_add hr', Real.rpow_mul hr'.le, show (radius ^ a) ^ (100 : ℝ) = (radius ^ a) ^ (100 : ℕ) by norm_cast] <;> ring
      _ ≤ scale * radius ^ c :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hc) hs
      _ < _ := hn
  have liftDegree (t : ℕ) (ht : (t : ℝ) * (((m : ℝ) * ℓ + 2) * d₁) < (size : ℝ)) :
      t * ((m * ℓ + 2) * d₁) < size := by
    exact_mod_cast ht
  apply liftDegree
  rw [Nat.cast_pow]
  exact h

end Q484.OnePlaceFull
