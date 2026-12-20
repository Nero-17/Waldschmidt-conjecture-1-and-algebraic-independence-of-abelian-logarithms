import Q484.Smooth.IdealNorm

namespace Q484.Signed.Direct
open Q484.Smooth NumberField

theorem sampled_ideal_cost {F : Type} [Field F] [NumberField F]
    {D : Ideal (𝓞 F)} {grid len n t : ℕ} {W U gain : ℝ}
    (hD : D ≠ ⊥) (hu : 1 ≤ U) (hW : 0 ≤ W)
    (hbits : normalizedLogNorm D / Real.log 2 ≤ W)
    (hgrid : Real.logb 2 (grid:ℝ) ≤ W)
    (hlen : ((3+(len+1)*n:ℕ):ℝ) ≤ U) (ht : (t:ℝ) ≤ U^100)
    (hcost : 5*U^101*W ≤ gain/3) :
    D^(3+(len+1)*n) ≠ ⊥ ∧
    (t:ℝ) * (normalizedLogNorm (D^(3+(len+1)*n)) / Real.log 2 +
      Real.logb 2 (grid:ℝ)) ≤ gain/3 := by
  refine ⟨pow_ne_zero _ hD, ?_⟩
  have hpow : ∀ k : ℕ, normalizedLogNorm (D^k) / Real.log 2 =
      (k:ℝ) * (normalizedLogNorm D / Real.log 2) := by
    intro k
    unfold normalizedLogNorm
    rw [map_pow, Nat.cast_pow, Real.log_pow, mul_div_assoc, mul_div_assoc]
  rw [hpow]
  have hw := le_mul_of_one_le_left hW hu
  have hb := add_le_add ((mul_le_mul_of_nonneg_left hbits (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hlen hW)) (hgrid.trans hw)
  have hu₀ := zero_le_one.trans hu
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg t)).trans
    ((mul_le_mul_of_nonneg_right ht (by positivity)).trans (le_trans ?_ hcost))
  rw [pow_succ U 100]
  nlinarith only [show 0 ≤ U^100 * U * W by positivity]

#print axioms sampled_ideal_cost
end Q484.Signed.Direct
