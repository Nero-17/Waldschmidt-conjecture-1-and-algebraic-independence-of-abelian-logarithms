import Q484.HeightFull.RankArchLongBaseMap
import Q484.HeightFull.CommonFrame
import Q484.HeightFull.ChosenTwistSmall
import Q484.HeightFull.MarkedOrbitLocalInput
import Q484.HeightDisk.ZetaValue

namespace Q484.Height
open Q484.HeightFull Q484.HeightDisk Q484.HeightGrid PowerSeries
set_option maxHeartbeats 1800000
variable {F L : Type} [Field F] [CharZero F] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]

theorem rankArchTorusVectorBase (σ : F →+* L)
    (E : WeierstrassCurve ℚ_[p]) (W T : PowerSeries ℚ_[p])
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (D : WeierstrassCurve L) (U Z : PowerSeries L)
    (hF : PowerSeries.map (algebraMap ℚ_[p] L) (longX W⁻¹ T E.b₂) = longX U⁻¹ Z D.b₂)
    (z : ℚ_[p]) (hn : z ≠ 0) (deep : ‖z‖ ≤ ((p:ℝ)^10)⁻¹)
    (s : ℚ) (hs : (s : ℚ_[p]) = -2 * longShortX E W T z / longShortY E W T z)
    (b : F) (hb : b = -(1 / (s : F))) :
    let f := algebraMap ℚ_[p] L
    let t := longL E W T z - 1 / (-2 * longShortX E W T z / longShortY E W T z)
    ‖z‖ ≤ ((p:ℝ)^6)⁻¹ ∧ ‖t‖ ≤ ((p:ℝ)^6)⁻¹ ∧
      σ b = f t - longL D U Z (f z) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : 0 < (p:ℝ) := zero_lt_one.trans hp1
  have hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹ :=
    deep.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1.le (by decide)))
  refine ⟨hz,twistSmall p E W T h1 h2 h3 h4 h6 hw hflow z hz hn deep,?_⟩
  obtain ⟨ha0,hA,ht,ha1,ht1,hb2,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  have hlog := (longUnits p W⁻¹ T E.a₁ E.b₂ ha0 hA ht ha1 ht1 hb2).2.2.2.2.1
  have hr : (p:ℝ)^2 * ‖z‖ < 1 := by
    calc
      _ ≤ (p:ℝ)^2 * ((p:ℝ)^6)⁻¹ := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = ((p:ℝ)^4)⁻¹ := by field_simp
      _ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by decide))
  have hd := hValue_summable (A := (p:ℝ)^2) (B := (p:ℝ)^2)
    (P := derivative (sigmaLog (longX W⁻¹ T E.b₂))) (by
      intro n
      rw [coeff_derivative,norm_mul]
      have h : ‖(n : ℚ_[p]) + 1‖ ≤ 1 := by
        simpa using IsUltrametricDist.norm_natCast_le_one ℚ_[p] (n+1)
      exact (mul_le_of_le_one_right (norm_nonneg _) h).trans
        (by simpa only [pow_succ',Nat.cast_add_one] using hlog (n+1))) (by positivity) hr
  have eq : algebraMap ℚ_[p] L (longL E W T z) = longL D U Z (algebraMap ℚ_[p] L z) := by
    rw [longL,map_add,map_inv₀,rankArchHValueMap _ z hd.of_norm,series_derivative_map,
      series_log_map,hF,longL]
  rw [hb,← hs,map_sub,eq,map_neg,map_div₀,map_one,map_ratCast,map_div₀,map_one,map_ratCast]
  ring

#print axioms rankArchTorusVectorBase
end Q484.Height
