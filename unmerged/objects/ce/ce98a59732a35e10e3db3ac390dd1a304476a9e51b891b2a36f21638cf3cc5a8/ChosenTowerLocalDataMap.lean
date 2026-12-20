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

theorem chosenTowerLocalDataMap (g : F →+* L)
    (E : WeierstrassCurve ℚ_[p]) (W T : PowerSeries ℚ_[p])
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (D : WeierstrassCurve L) (U Z : PowerSeries L)
    (hF : PowerSeries.map (algebraMap ℚ_[p] L) (longX W⁻¹ T E.b₂) = longX U⁻¹ Z D.b₂)
    (z y : ℚ_[p]) (a b : ℚ) (c t : F) (hc : c = (a:F)⁻¹) (ht' : t = (b:F))
    (data : ‖z‖ ≤ ((p:ℝ)^6)⁻¹ ∧ z ≠ 0 ∧
      (a:ℚ_[p]) = hValue (longX W⁻¹ T E.b₂) z / z^2 ∧
      (b:ℚ_[p]) = -2*hValue (ySeries (longX W⁻¹ T E.b₂)) z / z^3 ∧ y = longL E W T z) :
    let q := algebraMap ℚ_[p] L z
    ‖q‖ ≤ ((p:ℝ)^6)⁻¹ ∧ q ≠ 0 ∧
    (g c)⁻¹ = hValue (longX U⁻¹ Z D.b₂) q / q^2 ∧
    g t = -2*hValue (ySeries (longX U⁻¹ Z D.b₂)) q / q^3 ∧
    algebraMap ℚ_[p] L y = q⁻¹ + hValue (derivative (sigmaLog (longX U⁻¹ Z D.b₂))) q := by
  obtain ⟨hz,hn,hx,hy,hyz⟩ := data
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : 0 < (p:ℝ) := zero_lt_one.trans hp1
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
  have units := longUnits p W⁻¹ T E.a₁ E.b₂ ha0 hA ht ha1 ht1 hb2
  have hs (P : PowerSeries ℚ_[p]) (h : UnitBound ((p:ℝ)^2) P) :=
    (hValue_summable (P:=P) (A:=1) (B:=(p:ℝ)^2)
      (by simpa only [one_mul] using h.2) (by positivity) hr).of_norm
  have hX := hs _ (units.1.mono hp1.le (by rw [pow_two]; exact le_mul_of_one_le_right hp0.le hp1.le))
  have hY := hs _ units.2.2.1
  dsimp only
  refine ⟨by simpa only [norm_algebraMap'] using hz, (map_ne_zero (algebraMap ℚ_[p] L)).2 hn,?_,?_,?_⟩
  · have ex := congrArg (algebraMap ℚ_[p] L) hx
    rw [map_ratCast,map_div₀,map_pow,rankArchHValueMap _ _ hX,hF] at ex
    rw [hc,map_inv₀,inv_inv,map_ratCast]
    exact ex
  · have ey := congrArg (algebraMap ℚ_[p] L) hy
    rw [map_ratCast,map_div₀,map_pow,map_mul,map_neg,map_ofNat,rankArchHValueMap _ _ hY,
      series_y_map,hF] at ey
    rw [ht',map_ratCast]
    exact ey
  · rw [hyz,longL,map_add,map_inv₀,rankArchHValueMap _ z hd.of_norm,series_derivative_map,
      series_log_map,hF]
#print axioms chosenTowerLocalDataMap
end Q484.Height

