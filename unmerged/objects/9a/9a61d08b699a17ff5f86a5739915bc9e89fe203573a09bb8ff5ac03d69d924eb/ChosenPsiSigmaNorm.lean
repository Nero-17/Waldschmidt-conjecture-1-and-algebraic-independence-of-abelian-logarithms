import Q484.HeightDisk.ModelFrame
import Q484.HeightDisk.SmallUnit

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem chosenPsiSigmaNorm (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    ‖q * hValue (sigmaSeries (longX W⁻¹ T E.b₂)) q‖ = ‖q‖ := by
  obtain ⟨ha0,ha,ht,ha1,ht1,hb,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  obtain ⟨_,_,_,_,_,hv,_⟩ := longUnits p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have h5 := hv.mono (one_le_pow₀ hp1) (pow_le_pow_right₀ hp1 (by decide : 3 ≤ 5))
  rw [norm_mul, smallUnit_hValue hp2 _ (by rw [coeff_zero_eq_constantCoeff]; exact h5.1) h5.2 hq, mul_one]

#print axioms chosenPsiSigmaNorm
end Q484.HeightDisk
