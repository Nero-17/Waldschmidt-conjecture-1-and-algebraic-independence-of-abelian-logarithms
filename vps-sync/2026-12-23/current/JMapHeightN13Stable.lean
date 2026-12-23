import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
namespace Q484.OneEquation
open Filter

/-- Comparison (1) for all admissible complements contradicts the averaged
lower bound for one such complement whenever the complex action moves W. -/
theorem n13_all_parameters {V P : Type*} {Choices : ℕ → Type*}
    (W : ℕ → Set V) (T : ℕ → P → V → V)
    (D degree : ℕ → ℝ) (bad : ∀ n, Choices n → ℝ) (a c : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hD : Tendsto D atTop atTop)
    (hdeg : ∀ᶠ n in atTop, 0 ≤ degree n)
    (comparison : ∀ᶠ n in atTop, ∀ C, bad n C < D n ^ (-a) * degree n)
    (average : ∀ᶠ n in atTop, (∃ u, ¬ T n u '' W n ⊆ W n) →
      ∃ C, c * D n ^ (-a/2) * degree n ≤ bad n C) :
    ∀ᶠ n in atTop, ∀ u, T n u '' W n ⊆ W n := by
  have grow := (tendsto_rpow_atTop (show 0 < a/2 by positivity)).comp hD
  filter_upwards [hdeg,comparison,average,hD.eventually (eventually_gt_atTop 0),
    grow.eventually (eventually_ge_atTop (1/c))] with n hn upper lower hd large
  intro u
  by_contra moved
  obtain ⟨C,hC⟩ := lower ⟨u,moved⟩
  have scale : 1 ≤ c * D n ^ (a/2) := by
    change 1 / c ≤ D n ^ (a/2) at large
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp large
  have h := mul_le_mul_of_nonneg_right scale (Real.rpow_nonneg hd.le (-a))
  rw [one_mul,mul_assoc,← Real.rpow_add hd,show a/2 + -a = -a/2 by ring] at h
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right h hn).trans hC)) (upper C)
#print axioms n13_all_parameters
end Q484.OneEquation
