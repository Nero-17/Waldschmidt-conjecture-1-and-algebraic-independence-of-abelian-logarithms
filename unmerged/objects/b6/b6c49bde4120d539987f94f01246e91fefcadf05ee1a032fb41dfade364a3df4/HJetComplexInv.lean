import Q484.HeightFull.ShortSeries
namespace Q484.Height
open Q484.HeightGrid PowerSeries Filter Topology
open FormalMultilinearSeries

theorem ShortSeries.analytic_value {P : PowerSeries ℂ} {f : ℂ → ℂ}
    (h : ShortSeries P f) : AnalyticAt ℂ (hValue P) 0 := by
  obtain ⟨q,hq,ne⟩ := (h.and self_mem_nhdsWithin).exists
  let p := ofScalars ℂ (fun n => coeff n P)
  have hr : 0 < p.radius := by
    have nq : q ≠ 0 := ne
    refine lt_of_lt_of_le (show 0 < (‖q‖₊ : ENNReal) from ENNReal.coe_pos.mpr (nnnorm_pos.mpr nq))
      (p.le_radius_of_summable_norm ?_)
    simpa [p,norm_mul,norm_pow] using hq.1
  have e : hValue P = p.sum := by
    funext x
    exact (ofScalars_sum_eq (fun n => coeff n P) x).symm
  rw [e]
  exact (p.hasFPowerSeriesOnBall hr).analyticAt

theorem ShortSeries.taylor {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    ShortSeries (PowerSeries.mk fun n => iteratedDeriv n f 0 / n.factorial) f := by
  obtain ⟨r,hr,hrd⟩ := Metric.eventually_nhds_iff_ball.mp h.eventually_analyticAt
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hr)] with q hq
  have ht := Complex.hasSum_taylorSeries_on_ball
    (show DifferentiableOn ℂ f (Metric.ball 0 r) from
      fun w hw => (hrd w hw).differentiableAt.differentiableWithinAt) hq
  have hq' : HasSum (fun n => coeff n (PowerSeries.mk
      (fun i => iteratedDeriv i f 0 / i.factorial)) * q ^ n) (f q) := by
    simpa only [coeff_mk, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm,
      mul_left_comm, mul_assoc] using ht
  exact ⟨hq'.summable.norm,hq'.tsum_eq⟩

theorem ShortSeries.inv {P : PowerSeries ℂ} {f : ℂ → ℂ}
    (h : ShortSeries P f) (h0 : coeff 0 P = 1) :
    ShortSeries P⁻¹ (fun q => (f q)⁻¹) := by
  have v : hValue P 0 = 1 := by
    unfold hValue
    rw [tsum_eq_single 0]
    · simp [h0]
    · intro n hn; simp [hn]
  have ne := v.trans_ne one_ne_zero
  let Q := PowerSeries.mk (fun n => iteratedDeriv n (fun q => (hValue P q)⁻¹) 0 / n.factorial)
  have k : ShortSeries Q (fun q => (f q)⁻¹) := by
    have ha := ShortSeries.taylor (h.analytic_value.inv ne)
    filter_upwards [ha,h] with q hq he
    exact ⟨hq.1,hq.2.trans (congrArg Inv.inv he.2)⟩
  have eq : P * Q = 1 := by
    have he := (h.mul k).eq (ShortSeries.const 1) (by
      filter_upwards [h,(h.analytic_value.continuousAt.eventually_ne ne).filter_mono
        nhdsWithin_le_nhds] with q hq hn
      exact mul_inv_cancel₀ (hq.2.symm.trans_ne hn))
    simpa using he
  have inv := PowerSeries.mul_inv_cancel P (by rw [← coeff_zero_eq_constantCoeff,h0]; exact one_ne_zero)
  have he : P⁻¹ = Q := mul_left_cancel₀ (by intro hp; simp [hp] at h0) (inv.trans eq.symm)
  rw [he]
  exact k

#print axioms ShortSeries.inv
end Q484.Height
