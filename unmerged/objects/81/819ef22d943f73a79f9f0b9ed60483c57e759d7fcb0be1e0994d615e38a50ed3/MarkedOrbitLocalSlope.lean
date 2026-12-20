import Q484.HeightDisk.LongGroupEquiv
import Q484.HeightDisk.FlowUnit
import Q484.JointCrystal.CurveBoxSigmaVertical

namespace Q484.HeightFull
open Q484.HeightDisk Q484.HeightGrid PowerSeries Filter Topology

theorem markedOrbitLocalSlope (p : ℕ) [hp : Fact p.Prime] (E : WeierstrassCurve ℚ_[p])
    (W T : PowerSeries ℚ_[p])
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W)) :
    Tendsto (fun z => (-longPointX E W T z / (longPointY E W T z +
      (E.a₁ * longPointX E W T z + E.a₃)/2))/z) (𝓝[≠] 0) (𝓝 1) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have ht := (flowUnit p E W T h1 h2 h3 h4 h6 hw hflow).1
  have hu : Tendsto (hValue T) (𝓝[≠] (0 : ℚ_[p])) (𝓝 1) := by
    have h := Q484.JointCrystal.curveBoxSigmaLimit (B := T) (A := 1) (R := p)
      (fun n => by simpa using ht.2 n) hp0.le
    rwa [ht.1] at h
  have hz : Tendsto (fun z : ℚ_[p] => z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have small := hz.norm.eventually (gt_mem_nhds
    (show ‖(0 : ℚ_[p])‖ < ((p:ℝ)^6)⁻¹ by rw [norm_zero]; positivity))
  have hv : Tendsto (fun z => -1 / longPointY E W T z) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hc : Tendsto (fun z : ℚ_[p] => ‖z‖^3) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hz.norm.pow 3
    apply hc.congr'
    filter_upwards [small,self_mem_nhdsWithin] with z hsz hn
    exact (longPoint p E W T h1 h2 h3 h4 h6 hw hflow z hsz.le hn).2.2.2.2.2.symm
  have hd : Tendsto (fun z => 1 - (E.a₁ * (z * hValue T z) +
      E.a₃ * (-1 / longPointY E W T z))/2) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℚ_[p]))).sub
      (((hz.mul hu).const_mul E.a₁ |>.add (hv.const_mul E.a₃)).div_const 2)
  apply (show Tendsto _ _ (𝓝 (1 : ℚ_[p])) from
    (one_div_one : (1:ℚ_[p])/1 = 1) ▸ hu.div hd one_ne_zero).congr'
  filter_upwards [small,self_mem_nhdsWithin] with z hsz hn
  have hzn : z ≠ 0 := hn
  have h := longPoint p E W T h1 h2 h3 h4 h6 hw hflow z hsz.le hzn
  have hy := h.2.2.2.1
  change hValue T z / (1 - (E.a₁ * (z * hValue T z) +
      E.a₃ * (-1 / longPointY E W T z))/2) = _
  rw [h.2.2.2.2.1, show hValue T z = (-longPointX E W T z / longPointY E W T z)/z by
    rw [← h.2.2.2.2.1,mul_div_cancel_left₀ _ hzn]]
  rw [show 1 - (E.a₁ * (-longPointX E W T z / longPointY E W T z) +
      E.a₃ * (-1 / longPointY E W T z))/2 =
      (longPointY E W T z + (E.a₁ * longPointX E W T z + E.a₃)/2)/longPointY E W T z by
        field_simp; ring]
  rw [div_right_comm,div_div_div_cancel_right₀ hy]

#print axioms markedOrbitLocalSlope
end Q484.HeightFull
