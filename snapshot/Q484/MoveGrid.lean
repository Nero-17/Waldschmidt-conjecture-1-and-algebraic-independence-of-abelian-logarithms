import Q484.OnePlaceFull.SingleWeightedGrid

namespace Q484.OnePlaceFull

open scoped Classical

/-- The smallest common interpolation grid, with the sampling count evaluated
before choosing the exponential budget. -/
theorem moveGridSize {V : Type} [Fintype V] (U m ℓ d₁ : ℕ) (A : ℝ)
    (h : ((U ^ 100 * ((m * ℓ + 2) * d₁) + 1 : ℕ) : ℝ) ^ Fintype.card V ≤
      (2 : ℝ) ^ (A * (U : ℝ))) :
    ∃ size : ℕ, U ^ 100 * ((m * ℓ + 2) * d₁) < size ∧
      (Fintype.card (V → Fin size) : ℝ) ≤ (2 : ℝ) ^ (A * (U : ℝ)) ∧
      ∃ grid : V → Fin size → ℤ, ∀ a, Function.Injective (grid a) := by
  classical
  refine ⟨U ^ 100 * ((m * ℓ + 2) * d₁) + 1, Nat.lt_succ_self _, ?_,
    fun _ i => (i.val : ℤ), ?_⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact h
  · intro a i j hij
    apply Fin.ext
    exact_mod_cast (show (i.val : ℤ) = (j.val : ℤ) from hij)

/-- A single bound on the evaluation error supplies both the unit error
condition and the amplified error bound used by gridFit. -/
theorem moveGridError {H B δ scale : ℝ} (m ℓ t : ℕ)
    (hH : 1 ≤ H) (hB : 1 ≤ B) (hs : 0 ≤ scale)
    (he : δ ≤ (2 : ℝ) ^ (-scale) / (H ^ 2 * B ^ (m * ℓ)) ^ (t + 1)) :
    δ ≤ 1 ∧ H * (δ * B ^ (m * ℓ) * H) *
      (H * (B ^ (m * ℓ) * H)) ^ t ≤ (2 : ℝ) ^ (-scale) := by
  have hbase : 1 ≤ H ^ 2 * B ^ (m * ℓ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH) (one_le_pow₀ hB)
  have hp : 1 ≤ (H ^ 2 * B ^ (m * ℓ)) ^ (t + 1) := one_le_pow₀ hbase
  have hpos := lt_of_lt_of_le zero_lt_one hp
  constructor
  · apply he.trans
    apply (div_le_iff₀ hpos).2
    rw [one_mul]
    exact (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2)
      (neg_nonpos.mpr hs)).trans hp
  · have h := (le_div_iff₀ hpos).1 he
    rw [pow_succ] at h
    rw [show H * (B ^ (m * ℓ) * H) = H ^ 2 * B ^ (m * ℓ) by ring]
    convert h using 1 <;> ring

end Q484.OnePlaceFull
