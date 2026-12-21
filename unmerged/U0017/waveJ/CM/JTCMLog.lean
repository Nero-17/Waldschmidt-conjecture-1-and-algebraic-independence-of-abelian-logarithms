import Mathlib

open Filter Topology

namespace Q484.JointCrystal

theorem cm_laurent_clear_partial {F : Type*} [Field F] (a : ℕ → F)
    (q : F) (hq : q ≠ 0) (r N : ℕ) :
    q ^ r * (∑ n ∈ Finset.range N, a n * q ^ ((n : ℤ) - (r : ℤ))) =
      ∑ n ∈ Finset.range N, a n * q ^ n := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast]
  field_simp

theorem cm_laurent_clear_limit {F : Type*} [NormedField F] (a : ℕ → F)
    (q : F) (hq : q ≠ 0) (r : ℕ) (v : F)
    (h : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range N, a n * q ^ ((n : ℤ) - (r : ℤ))) atTop (𝓝 v)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, a n * q ^ n)
      atTop (𝓝 (q ^ r * v)) := by
  simpa only [cm_laurent_clear_partial a q hq r] using h.const_mul (q ^ r)

-- The two Laurent expansions use one common pole bound after zero padding.
theorem cm_opposite_chart_of_laurent {F : Type*} [NormedField F]
    (a b : ℕ → F) (q : F) (hq : q ≠ 0) (r : ℕ) (u v s x t : F)
    (hu : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range N, a n * q ^ ((n : ℤ) - (r : ℤ))) atTop (𝓝 (u * v)))
    (hx : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range N, b n * q ^ ((n : ℤ) - (r : ℤ)))
        atTop (𝓝 (s ^ 2 * (x - t))))
    (coeff : ∀ n, a n = b n) :
    u * v = s ^ 2 * (x - t) := by
  have heq : a = b := funext coeff
  subst b
  exact mul_left_cancel₀ (pow_ne_zero r hq)
    (tendsto_nhds_unique (cm_laurent_clear_limit a q hq r _ hu)
      (cm_laurent_clear_limit a q hq r _ hx))

end Q484.JointCrystal
