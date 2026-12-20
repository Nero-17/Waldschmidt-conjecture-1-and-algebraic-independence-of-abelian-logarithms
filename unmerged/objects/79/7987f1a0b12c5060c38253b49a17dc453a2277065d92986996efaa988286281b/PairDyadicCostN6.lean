import Q484.SingleCrystal.DyadicEndpointInput

namespace Q484.SingleCrystal
open Real Q484.Scales

private theorem pairCostLogN6 (n : ℕ) (a b d z h : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hz : 0 < z)
    (cost : ((n+1 : ℕ) : ℝ) * log (max 1 a) + (2:ℝ) * log (max 1 b) +
      (n:ℝ) * log (max 1 d) ≤ log z + h * log 2) :
    a^(n+1) * b^2 * d^n ≤ 1 + z * (2:ℝ)^h := by
  have pa : 0 < max 1 a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have pb : 0 < max 1 b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have pd : 0 < max 1 d := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc
    _ ≤ (max 1 a)^(n+1) * (max 1 b)^2 * (max 1 d)^n := by
      gcongr <;> exact le_max_right _ _
    _ ≤ z * (2:ℝ)^h := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow, Real.log_mul hz.ne' (by positivity), Real.log_rpow (by norm_num)]
      push_cast at cost ⊢
      exact cost
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

theorem pairDyadicCostN6 (m s cardX wave rank U M T bits₀ precision width : ℕ)
    (c entryCost : ℝ) (he : 0 ≤ entryCost)
    (cost : ((m*s+1 : ℕ) : ℝ) * log (max 1 (cardX:ℝ)) +
      (2:ℝ) * log (max 1 (2^M + 2 / (2 : ℝ)^bits₀)) +
      ((m*s:ℕ):ℝ) * log (max 1 ((wave:ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * entryCost) +
        (rank:ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits₀))) ≤
      log (sqrt (Fintype.card ((Fin 3 → Fin (m*s) → Fin 2) × (Fin 2 → Fin width)))) +
        (precision:ℝ)*(smoothR precision)^c * log 2)
    (hw : 0 < width) :
    (cardX:ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits₀)^2 *
      ((wave:ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * entryCost) +
        (rank:ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits₀))^(m*s) ≤
      1 + sqrt (Fintype.card ((Fin 3 → Fin (m*s) → Fin 2) × (Fin 2 → Fin width))) *
        (2:ℝ)^((precision:ℝ)*(smoothR precision)^c) := by
  letI : NeZero width := ⟨hw.ne'⟩
  refine pairCostLogN6 (m*s) _ _ _ _ _ (by positivity) (by positivity) (by positivity) ?_ cost
  exact Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)

#print axioms pairDyadicCostN6
end Q484.SingleCrystal
