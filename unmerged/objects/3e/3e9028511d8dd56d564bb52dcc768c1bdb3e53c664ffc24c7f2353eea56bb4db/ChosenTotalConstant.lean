import Q484.HeightFull.ChosenTotalTorus
namespace Q484.HeightGrid
open MvPowerSeries Filter
variable {d : ℕ} {K : Type} [NormedField K] [IsUltrametricDist K]
theorem chosenTotalSums.constantBound {P : PowerSeries (MvPowerSeries (Fin d) K)}
    {a : MvPowerSeries (Fin d) K} (hs : chosenTotalSums P a)
    {M : ℝ} (hm : 0 ≤ M)
    (h0 : ∀ h, ‖constantCoeff (PowerSeries.coeff h P)‖ ≤ M) :
    ‖constantCoeff a‖ ≤ M := by
  have ht := hs 0
  simp only [coeff_zero_eq_constantCoeff] at ht
  apply le_of_tendsto ht.norm
  exact Eventually.of_forall fun s =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hm (fun i _ => h0 i)

#print axioms chosenTotalSums.constantBound
end Q484.HeightGrid
