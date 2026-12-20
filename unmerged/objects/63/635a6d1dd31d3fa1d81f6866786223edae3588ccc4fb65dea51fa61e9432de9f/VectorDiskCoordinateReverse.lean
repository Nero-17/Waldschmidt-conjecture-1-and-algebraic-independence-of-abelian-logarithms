import Q484.HeightFull.VectorDiskCoordinate
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
open scoped Classical
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 2000000

theorem vectorDiskCoordinateReverse (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : K) (hn : q ≠ 0)
    (deep : ‖q‖ ≤ ((p:ℝ)^10)⁻¹) (b : K)
    (hb : ‖b + longL E W T q‖ ≤ ((p:ℝ)^6)⁻¹) :
    (p:ℝ)^20 ≤ ‖longPointX E W T q‖ ∧
    ‖b - longPointY E W T q / longPointX E W T q - E.a₁/2‖ ≤ ((p:ℝ)^6)⁻¹ := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹ := by
    exact deep.trans ((inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hp1.le (by decide : 6 ≤ 10)))
  constructor
  · have nq := norm_pos_iff.mpr hn
    rw [(longPoint p E W T h1 h2 h3 h4 h6 hw hflow q hq hn).2.1,
      ← inv_inv ((p:ℝ)^20),inv_le_inv₀ (by positivity) (by positivity),
      show (p:ℝ)^20 = ((p:ℝ)^10)^2 by ring,← inv_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) deep _
  · have err := vectorDiskCoordinate p E W T h1 h2 h3 h4 h6 hw hflow q hq hn deep
      (longPointY E W T q / longPointX E W T q + E.a₁/2) (by
        rw [add_sub_cancel_left,sub_self,norm_zero]; positivity)
    convert (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hb ((norm_neg _).trans_le err)) using 2
    ring
#print axioms vectorDiskCoordinateReverse
end Q484.HeightDisk
