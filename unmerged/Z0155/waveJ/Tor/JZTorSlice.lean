import Mathlib

open MeasureTheory
open scoped ENNReal
namespace Q484.Local

theorem fwSliceLengthOfPower {k : ℕ} (hk : 0 < k)
    {m c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ)
    (h : c * m ^ k ≤ (2 * (k : ℝ)) ^ k * δ) :
    m ≤ 2 * (k : ℝ) * (δ / c) ^ (1 / (k : ℝ)) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hroot : ((δ / c) ^ (1 / (k : ℝ))) ^ k = δ / c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hδ hc.le), one_div,
      inv_mul_cancel₀ hk', Real.rpow_one]
  by_contra! hm
  have ht := pow_lt_pow_left₀ hm (by positivity) hk.ne'
  rw [mul_pow, hroot, ← mul_div_assoc, div_lt_iff₀ hc] at ht
  rw [mul_comm (m ^ k)] at ht
  exact (not_lt_of_ge h) ht

theorem fwSliceUnionLength {ι : Type} [Fintype ι]
    (pieces : ι → Set ℝ) (S : Set ℝ) (hS : S ⊆ ⋃ i, pieces i)
    (k : ι → ℕ) (c δ : ι → ℝ)
    (hk : ∀ i, 0 < k i) (hc : ∀ i, 0 < c i) (hδ : ∀ i, 0 ≤ δ i)
    (hf : ∀ i, volume (pieces i) ≠ ∞)
    (hp : ∀ i, c i * (volume (pieces i)).toReal ^ k i ≤
      (2 * (k i : ℝ)) ^ k i * δ i) :
    volume S ≤ ∑ i, ENNReal.ofReal
      (2 * (k i : ℝ) * (δ i / c i) ^ (1 / (k i : ℝ))) := by
  refine (measure_mono hS).trans ((measure_iUnion_le (μ := volume) pieces).trans ?_)
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (ENNReal.ofReal_toReal (hf i)).symm.le.trans
    (ENNReal.ofReal_le_ofReal (fwSliceLengthOfPower (hk i) (hc i) (hδ i) (hp i)))

end Q484.Local

