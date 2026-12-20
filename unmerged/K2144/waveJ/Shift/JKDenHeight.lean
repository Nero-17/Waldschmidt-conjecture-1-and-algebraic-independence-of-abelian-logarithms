import JShiftDen

namespace Q484.Main
open Finset

/-- Apply at the sample and with the nonvanishing proof returned by
common_shift_clear_fractions. The budget is charged once per test. -/
theorem common_shift_den_height
    {Sample Test Place K : Type} [Fintype Test] [Fintype Place] [Field K]
    (den : Sample → Test → K) (s : Sample) (hn : ∀ t, den s t ≠ 0)
    (ab : Place → K →*₀ ℝ) (weight : Place → ℝ)
    (hw : ∀ v, 0 ≤ weight v) (budget : Test → ℝ)
    (each : ∀ t, (∑ v, weight v * max 0 (Real.log (ab v (den s t)))) ≤ budget t) :
    (∑ v, weight v * max 0 (Real.log (ab v (∏ t, den s t)))) ≤ ∑ t, budget t := by
  classical
  have localBound (v : Place) (u : Finset Test) :
      max 0 (Real.log (ab v (∏ t ∈ u, den s t))) ≤
        ∑ t ∈ u, max 0 (Real.log (ab v (den s t))) := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert t u ht ih =>
      have hprod : (∏ i ∈ u, den s i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
      rw [prod_insert ht, sum_insert ht, map_mul,
        Real.log_mul ((map_ne_zero (ab v)).mpr (hn t)) ((map_ne_zero (ab v)).mpr hprod)]
      exact max_le (add_nonneg (le_max_left _ _) ((le_max_left _ _).trans ih))
        (add_le_add (le_max_right _ _) ((le_max_right _ _).trans ih))
  calc
    _ ≤ ∑ v, weight v * ∑ t, max 0 (Real.log (ab v (den s t))) :=
      sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (localBound v univ) (hw v))
    _ = ∑ t, ∑ v, weight v * max 0 (Real.log (ab v (den s t))) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := sum_le_sum (fun t _ => each t)

end Q484.Main
#print axioms Q484.Main.common_shift_den_height
