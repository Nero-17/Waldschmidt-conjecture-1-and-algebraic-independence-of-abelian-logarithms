import Q484.HeightDisk.PointDerivative
import Q484.HeightDisk.PointDifferentiableY
import Q484.HeightDisk.AffineDerivativeY

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem pointDerivativeY (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hne : q ≠ 0) :
    HasDerivAt (longPointY E W T)
      (3 * longPointX E W T q ^ 2 + 2 * E.a₂ * longPointX E W T q +
        E.a₄ - E.a₁ * longPointY E W T q) q := by
  refine affineDerivativeY E (longPointX E W T) (longPointY E W T) ?_
    (pointDerivative p E W T h1 h2 h3 h4 h6 hw hflow q hq hne) ?_
    (pointDifferentiableY p E W T h1 h2 h3 h4 h6 hw hflow q hq hne)
  · filter_upwards [Metric.ball_mem_nhds q (norm_pos_iff.mpr hne), eventually_ne_nhds hne]
      with z hz hzn
    have hz' : ‖z - q‖ < ‖q‖ := by simpa only [Metric.mem_ball,dist_eq_norm] using hz
    have hle : ‖z‖ ≤ ((p:ℝ)^6)⁻¹ := by
      calc
        ‖z‖ = ‖z - q + q‖ := by rw [sub_add_cancel]
        _ ≤ max ‖z - q‖ ‖q‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ _ := max_le (hz'.le.trans hq) hq
    exact (longPoint p E W T h1 h2 h3 h4 h6 hw hflow z hle hzn).1
  · obtain ⟨ha0,ha,ht,ha1,ht1,hb,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
    have hy := (longDisk p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb).2.1.1.norm_hValue hq
    have hu : hValue (ySeries (longX W⁻¹ T E.b₂)) q ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
    have he : 2 * longPointY E W T q + E.a₁ * longPointX E W T q + E.a₃ =
        -2 * hValue (ySeries (longX W⁻¹ T E.b₂)) q / q^3 := by
      unfold longPointY
      ring
    rw [he]
    exact div_ne_zero (mul_ne_zero (by norm_num) hu) (pow_ne_zero 3 hne)

#print axioms pointDerivativeY
end Q484.HeightDisk
