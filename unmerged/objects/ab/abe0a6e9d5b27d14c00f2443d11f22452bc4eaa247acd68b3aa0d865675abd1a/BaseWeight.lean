import Q484.CompareFull.Initial
import Q484.OnePlaceFull.Weight

namespace Q484.OnePlaceFull
open Filter Q484.Scales Q484.Criterion
open scoped Classical

theorem eventualFixedBaseWeight {M : ℕ → ℕ} (hm : Tendsto M atTop atTop)
    {η : ℝ} (hη : 0 < η) (F : Type) [Field F] [NumberField F] [Algebra F ℂ]
    (x : F) (hx : star (algebraMap F ℂ x) ≠ algebraMap F ℂ x) :
    ∀ᶠ j in atTop, ∀ (K : Type) [Field K] [NumberField K] [Algebra F K]
      [FiniteDimensional F K],
      smoothR (M j) ^ (-η) * (Module.finrank ℚ K : ℝ) ≤
        ((paired (fixedSet F K)).card : ℝ) := by
  have ht := (tendsto_rpow_atTop hη).comp (smooth_top.comp hm)
  filter_upwards [ht.eventually (eventually_ge_atTop (Module.finrank ℚ F : ℝ))]
    with j hj
  intro K _ _ _ _
  apply fixed_paired_weight x hx
  rw [Real.rpow_neg (smoothR_pos _).le, inv_mul_eq_div]
  have hp := Real.rpow_pos_of_pos (smoothR_pos (M j)) η
  exact ((div_le_one hp).2 hj).trans (by norm_num)

end Q484.OnePlaceFull

