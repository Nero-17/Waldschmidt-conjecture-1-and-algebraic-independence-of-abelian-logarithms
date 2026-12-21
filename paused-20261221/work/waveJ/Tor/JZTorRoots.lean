import Mathlib

open scoped BigOperators
namespace Q484.Local

private theorem fwRootProductStrict {r : ℝ} (hr : 0 ≤ r) (n : ℕ)
    (f : Fin (n + 1) → ℝ) (hf : ∀ i, r < f i) :
    r ^ (n + 1) < ∏ i, f i := by
  induction n with
  | zero =>
    simpa using hf 0
  | succ n ih =>
    rw [Fin.prod_univ_succ, pow_succ' r (n + 1)]
    have ht := ih (fun i => f i.succ) (fun i => hf i.succ)
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (hf 0).le (pow_nonneg hr _))
      (mul_lt_mul_of_pos_left ht (hr.trans_lt (hf 0)))

/-- The enumeration may repeat a root once for each occurrence. -/
theorem fwComplexRootCover {n : ℕ} (a : Fin (n + 1) → ℂ)
    {r : ℝ} (hr : 0 ≤ r) :
    {z : ℂ | ‖∏ i, (z - a i)‖ ≤ r ^ (n + 1)} ⊆
      ⋃ i, Metric.closedBall (a i) r := by
  intro z hz
  change ‖∏ i, (z - a i)‖ ≤ r ^ (n + 1) at hz
  rw [norm_prod] at hz
  by_contra h
  apply (not_lt_of_ge hz)
  apply fwRootProductStrict hr n
  intro i
  by_contra! hi
  apply h
  exact Set.mem_iUnion.mpr ⟨i, Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩

/-- Application to a prepared section on a single coordinate slice. -/
theorem fwPreparedSliceRootCover {n : ℕ} (a : Fin (n + 1) → ℂ)
    (S : Set ℂ) (s : ℂ → ℝ) {c t r : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : t ≤ c * r ^ (n + 1))
    (hframe : ∀ z ∈ S, c * ‖∏ i, (z - a i)‖ ≤ s z) :
    {z : ℂ | z ∈ S ∧ s z ≤ t} ⊆ ⋃ i, Metric.closedBall (a i) r := by
  intro z hz
  apply fwComplexRootCover a hr
  exact le_of_mul_le_mul_left ((hframe z hz.1).trans (hz.2.trans ht)) hc

end Q484.Local
