import Mathlib

open scoped BigOperators

namespace Q484.U23

/-- The trace and the negative correction use the same multiplier.
The correction array is zero off the selected places. -/
theorem archTraceCorrection {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (selected : ι → Prop) (Y : E) (T Z : ι → E) (ξ center : ι → ℂ)
    (δ radius size weight err : ℝ)
    (hmain : ‖Y - ∑ i, center i • T i‖ ≤ δ)
    (hsize : ∀ i, ‖T i‖ ≤ size)
    (hoff : ∀ i, ¬ selected i → Z i = 0 ∧ ‖ξ i - center i‖ ≤ radius)
    (hon : ∀ i, selected i → center i = 0 ∧ ‖ξ i‖ ≤ weight ∧ ‖T i - Z i‖ ≤ err)
    (hr : 0 ≤ radius) (hs : 0 ≤ size) (hw : 0 ≤ weight) (he : 0 ≤ err) :
    ‖Y - (∑ i, ξ i • T i) - (-(∑ i, ξ i • Z i))‖ ≤
      δ + (Fintype.card ι : ℝ) * (radius * size + weight * err) := by
  have hlocal (i : ι) :
      ‖center i • T i - ξ i • T i + ξ i • Z i‖ ≤ radius * size + weight * err := by
    by_cases hz : ¬ selected i
    · obtain ⟨hz', hb⟩ := hoff i hz
      rw [hz', smul_zero, add_zero, ← sub_smul, norm_smul, norm_sub_rev]
      exact (mul_le_mul hb (hsize i) (norm_nonneg _) hr).trans
        (le_add_of_nonneg_right (mul_nonneg hw he))
    · obtain ⟨hc, hξ, ht⟩ := hon i (not_not.mp hz)
      rw [hc, zero_smul, zero_sub, neg_add_eq_sub, ← smul_sub, norm_smul,
        norm_sub_rev (Z i) (T i)]
      exact (mul_le_mul hξ ht (norm_nonneg _) hw).trans
        (le_add_of_nonneg_left (mul_nonneg hr hs))
  have hsum :
      ‖∑ i, (center i • T i - ξ i • T i + ξ i • Z i)‖ ≤
      (Fintype.card ι : ℝ) * (radius * size + weight * err) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : ι, (radius * size + weight * err) :=
        Finset.sum_le_sum fun i _ => hlocal i
      _ = _ := by simp [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have h := (norm_add_le _ _).trans (add_le_add hmain hsum)
  convert h using 2 <;> abel

end Q484.U23
