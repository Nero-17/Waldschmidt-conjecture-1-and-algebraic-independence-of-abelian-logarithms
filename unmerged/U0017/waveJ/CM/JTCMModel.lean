import Mathlib

namespace Q484.JointCrystal

variable {K : Type*} [Field K]

/-- Cancel the common formal factor before specializing the addition graph.
Its constant term may vanish. -/
theorem cm_formal_cross_coeff (s a b c d : PowerSeries K)
    (hs : s ≠ 0) (graph : s * (a * d) = s * (c * b)) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1),
      PowerSeries.coeff i a * PowerSeries.coeff (k - i) d) =
    ∑ i ∈ Finset.range (k + 1),
      PowerSeries.coeff i c * PowerSeries.coeff (k - i) b := by
  have h := congrArg (fun p : PowerSeries K => PowerSeries.coeff k p)
    (mul_left_cancel₀ hs graph)
  simpa only [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ] using h

theorem cm_formal_cross_triangle {F : Type*} [Field F] (σ : K →+* F)
    (s a b c d : PowerSeries K) (hs : s ≠ 0)
    (graph : s * (a * d) = s * (c * b)) (q : F) (n : ℕ) :
    (∑ k ∈ Finset.range n, (∑ i ∈ Finset.range (k + 1),
      σ (PowerSeries.coeff i a) * σ (PowerSeries.coeff (k - i) d)) * q ^ k) =
    ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range (k + 1),
      σ (PowerSeries.coeff i c) * σ (PowerSeries.coeff (k - i) b)) * q ^ k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (fun t : F => t * q ^ k)
    (by simpa only [map_sum, map_mul] using
      congrArg σ (cm_formal_cross_coeff s a b c d hs graph k))

end Q484.JointCrystal
