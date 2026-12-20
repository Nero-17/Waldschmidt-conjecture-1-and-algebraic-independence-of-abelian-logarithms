import Q484.HeightDisk.ZetaValue
import Q484.Local.FlowBall

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem longLContinuous (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (a : K) (ha : ‖a‖ ≤ ((p:ℝ)^6)⁻¹) (hne : a ≠ 0) :
    ContinuousAt (longL E W T) a := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : 0 < (p:ℝ) := zero_lt_one.trans hp1
  obtain ⟨ha0,hA,ht,ha1,ht1,hb,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  have hs := (longUnits p W⁻¹ T E.a₁ E.b₂ ha0 hA ht ha1 ht1 hb).2.2.2.2.1
  let F := longX W⁻¹ T E.b₂
  have hrad : 0 < ((p:ℝ)^2)⁻¹ := by positivity
  have hf := Q484.Local.flowBall (fun n => coeff n (derivative (sigmaLog F)))
    (M := (p:ℝ)^2) hrad (fun n => by
      rw [coeff_derivative, norm_mul]
      have hn : ‖(n : K) + 1‖ ≤ 1 := by
        simpa using IsUltrametricDist.norm_natCast_le_one K (n+1)
      refine (mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (norm_nonneg _) hn).trans (hs (n+1)))
        (by positivity : 0 ≤ (((p:ℝ)^2)⁻¹)^n)).trans ?_
      rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity : (p:ℝ)^2 ≠ 0),
        one_pow, mul_one])
  have hm : a ∈ Metric.eball (0 : K) (ENNReal.ofReal (((p:ℝ)^2)⁻¹)) := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff hrad).mpr
      (ha.trans_lt (inv_strictAnti₀ (by positivity : 0 < (p:ℝ)^2)
        (pow_lt_pow_right₀ hp1 (by decide : 2 < 6))))
  exact (continuousAt_id.inv₀ hne).add (hf.analyticAt_of_mem hm).continuousAt

#print axioms longLContinuous
end Q484.HeightDisk
