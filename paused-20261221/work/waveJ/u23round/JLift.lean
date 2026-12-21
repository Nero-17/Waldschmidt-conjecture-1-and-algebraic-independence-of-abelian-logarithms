import Q484.Spectral.LaurentNodes
import Q484.Spectral.LaurentError

namespace Q484.Spectral

/-- Simultaneous truncation and interpolation, retaining the original target
and the original correction in the squared Frobenius estimate. -/
theorem jointLaurentLift {ι : Type*} (entries : Finset ι)
    (Y G : ι → ℝ) (s : ι → Finset ℤ) (c : ι → ℤ → ℤ) (L m : ℕ)
    (hs : ∀ k, ∀ i ∈ s k, -(L : ℤ) ≤ i ∧ i ≤ L) :
    ∃ (Z : ι → ℝ) (w : Fin (2 * L + 1) → ℂ),
      (∀ k, ∃ n : ℤ, Z k = (n : ℝ) / 2 ^ m) ∧
      (∀ k, (Z k : ℂ) = ∑ j, w j * ∑ i ∈ s k, (c k i : ℂ) * laurentNodes L j ^ i) ∧
      (∑ k ∈ entries, (Y k - G k - Z k) ^ 2) ≤
        2 * (∑ k ∈ entries, (Y k - G k - ∑ i ∈ s k, (c k i : ℝ) * (2 : ℝ) ^ i) ^ 2) +
        2 * ((∑ k ∈ entries, (∑ i ∈ s k, |(c k i : ℝ)|) ^ 2) / (2 ^ (m + 1)) ^ 2) := by
  obtain ⟨w, hw⟩ := dyadicTrunc_interpolate L m (laurentNodes L)
    (laurentNodes_injective L) (laurentNodes_ne_zero L)
  refine ⟨fun k => dyadicTrunc (s k) (c k) m, w,
    fun k => dyadicTrunc_denominator (s k) (c k) m,
    fun k => hw (s k) (c k) (hs k), ?_⟩
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (dyadicTrunc_frobenius_sq entries s c m)
      (by norm_num : (0 : ℝ) ≤ 2)))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  nlinarith only [sq_nonneg (Y k - G k -
    2 * (∑ i ∈ s k, (c k i : ℝ) * (2 : ℝ) ^ i) + dyadicTrunc (s k) (c k) m)]

end Q484.Spectral
