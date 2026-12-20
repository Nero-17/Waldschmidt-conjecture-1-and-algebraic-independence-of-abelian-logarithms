import Q484.HeightDisk.ModelFrame
import Q484.HeightDisk.SmallUnit

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem flowUnit (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W)) :
    UnitBound (p:ℝ) T ∧ ∀ q : K, ‖q‖ ≤ ((p:ℝ)^6)⁻¹ → ‖hValue T q‖ = 1 := by
  have ht := (modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow).2.2.1
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp1 : (1:ℝ) ≤ p := by linarith
  refine ⟨ht, fun q hq => smallUnit_hValue hp2 T ?_ ?_ hq⟩
  · simpa only [coeff_zero_eq_constantCoeff] using ht.1
  · exact (ht.mono hp1 (le_self_pow₀ hp1 (by decide : (5:ℕ) ≠ 0))).2

#print axioms flowUnit
end Q484.HeightDisk
