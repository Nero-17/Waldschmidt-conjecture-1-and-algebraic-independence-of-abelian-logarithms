import Q484.HeightDisk.LongAffineValue
import Q484.HeightDisk.DiskValue

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem longXNorm (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hne : q ≠ 0) :
    ‖hValue (longX W⁻¹ T E.b₂) q / q^2 - E.b₂/12‖ = (‖q‖^2)⁻¹ := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hq0 := norm_pos_iff.mpr hne
  obtain ⟨ha0,ha,ht,ha1,ht1,hb,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  have hf := (longDisk p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb).1.1.norm_hValue hq
  have hx : ‖hValue (longX W⁻¹ T E.b₂) q / q^2‖ = (‖q‖^2)⁻¹ := by
    rw [norm_div,hf,norm_pow,one_div]
  have hr : (p:ℝ) * ‖q‖ < 1 := by
    calc
      _ ≤ (p:ℝ) * ((p:ℝ)^6)⁻¹ := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = ((p:ℝ)^5)⁻¹ := by field_simp
      _ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by decide))
  have hlt : ‖-(E.b₂/12)‖ < ‖hValue (longX W⁻¹ T E.b₂) q / q^2‖ := by
    rw [norm_neg,hx,← one_div,lt_div_iff₀ (by positivity)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (norm_b₂_div_twelve p E.b₂ hb)
      (by positivity : 0 ≤ ‖q‖^2)) ?_
    rw [← mul_pow]
    exact pow_lt_one₀ (by positivity) hr (by decide)
  rw [sub_eq_add_neg,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
    max_eq_left hlt.le,hx]

#print axioms longXNorm
end Q484.HeightDisk
