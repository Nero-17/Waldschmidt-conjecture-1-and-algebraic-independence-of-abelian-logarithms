import Q484.HeightFull.HJetMatch
import Q484.HeightFull.ShortFrame

namespace Q484.HeightGrid
open Filter Topology PowerSeries
noncomputable section

variable {X Y ζ : ℂ → ℂ} {z g : ℂ}

theorem HJet.complex_local (t : ℂ)
    (hx : ∀ᶠ w in 𝓝 z, HasDerivAt X (Y w) w)
    (hy : ∀ᶠ w in 𝓝 z, HasDerivAt Y (6 * (X w * X w) - g / 2) w)
    (hz : ∀ᶠ w in 𝓝 z, HasDerivAt ζ (-X w) w) :
    HJet (fun n => iteratedDeriv n X z) (fun n => iteratedDeriv n Y z)
      (fun n => iteratedDeriv n (fun w => t - ζ w) z) g := by
  have ha : AnalyticAt ℂ X z := by
    obtain ⟨U,hU,ho,hzU⟩ := mem_nhds_iff.mp hx
    exact DifferentiableOn.analyticAt (fun w hw => (hU hw).differentiableAt.differentiableWithinAt)
      (ho.mem_nhds hzU)
  constructor
  · intro n
    rw [iteratedDeriv_succ']
    exact Filter.EventuallyEq.iteratedDeriv_eq n (hx.mono fun w hw => hw.deriv)
  · intro n
    have eq : deriv Y =ᶠ[𝓝 z] (fun w => 6 * (X * X) w) - (fun _ => g / 2) :=
      hy.mono fun w hw => hw.deriv
    have h : ContDiffAt ℂ n X z := ha.contDiffAt
    have hh : ContDiffAt ℂ n (X * X) z := h.mul h
    rw [iteratedDeriv_succ',eq.iteratedDeriv_eq n,
      iteratedDeriv_sub (contDiffAt_const.mul hh) contDiffAt_const,
      iteratedDeriv_const,iteratedDeriv_const_mul _ hh,iteratedDeriv_mul h h]
    simp only [mul_assoc]
  · intro n
    have eq : deriv (fun w => t - ζ w) =ᶠ[𝓝 z] X := by
      filter_upwards [hz] with w hw
      simpa only [neg_neg] using (hw.const_sub t).deriv
    rw [iteratedDeriv_succ',eq.iteratedDeriv_eq n]

def logFibre (S : ℂ → ℂ) (z t w : ℂ) := Complex.log (S w / S z) - t * (w-z)

theorem kernel_logFibre {S : ℂ → ℂ} (t : ℂ) (hs : S z ≠ 0)
    (hd : ∀ᶠ w in 𝓝 z, HasDerivAt S (ζ w * S w) w)
    (hz : ∀ᶠ w in 𝓝 z, HasDerivAt ζ (-X w) w) :
    hJetKernel (fun n => iteratedDeriv n X z) (t - ζ z) =
      PowerSeries.mk (fun n => iteratedDeriv n (logFibre S z t) z / n.factorial) := by
  have hc := hd.self_of_nhds.continuousAt
  have slit : ∀ᶠ w in 𝓝 z, S w / S z ∈ Complex.slitPlane :=
    (hc.div_const (S z)).eventually (Complex.isOpen_slitPlane.eventually_mem
      (by simp [hs]))
  have d : deriv (logFibre S z t) =ᶠ[𝓝 z] fun w => ζ w - t := by
    filter_upwards [hd,slit,hc.eventually_ne hs] with w hw hsl hne
    have e := (((hw.div_const (S z)).clog hsl).sub
      (((hasDerivAt_id' w).sub_const z).const_mul t)).deriv
    unfold logFibre
    refine e.trans ?_
    field_simp
    <;> ring
  have d2 : deriv (deriv (logFibre S z t)) =ᶠ[𝓝 z] fun w => -X w := by
    apply d.deriv.trans
    exact hz.mono fun w hw => (hw.sub_const t).deriv
  ext n
  rw [hJetKernel,coeff_mk,coeff_mk]
  match n with
  | 0 => simp [logFibre,hs]
  | 1 => simp [d.self_of_nhds]
  | n+2 =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ',d2.iteratedDeriv_eq n]
    simp [iteratedDeriv_fun_neg,neg_div]

theorem kernel_logFibre_sum {S : ℂ → ℂ} (t : ℂ) (hs : S z ≠ 0)
    (hd : ∀ᶠ w in 𝓝 z, HasDerivAt S (ζ w * S w) w)
    (hz : ∀ᶠ w in 𝓝 z, HasDerivAt ζ (-X w) w) :
    ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n =>
      coeff n (hJetKernel (fun i => iteratedDeriv i X z) (t - ζ z)) * q^n)
        (Complex.log (S (z+q) / S z) - t*q) := by
  have ha : AnalyticAt ℂ S z := by
    obtain ⟨U,hU,ho,hzU⟩ := mem_nhds_iff.mp hd
    exact DifferentiableOn.analyticAt (fun w hw => (hU hw).differentiableAt.differentiableWithinAt)
      (ho.mem_nhds hzU)
  have hlog : AnalyticAt ℂ (logFibre S z t) z :=
    ((ha.div analyticAt_const hs).clog (by simp [hs])).sub
      (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  obtain ⟨r,hr,hrd⟩ := Metric.eventually_nhds_iff_ball.mp hlog.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with q hq
  have hq' : z + q ∈ Metric.ball z r := by simpa [Metric.mem_ball,dist_eq_norm] using hq
  have h := Complex.hasSum_taylorSeries_on_ball
    (show DifferentiableOn ℂ (logFibre S z t) (Metric.ball z r) from
      fun w hw => (hrd w hw).differentiableAt.differentiableWithinAt) hq'
  rw [kernel_logFibre t hs hd hz]
  simpa only [coeff_mk, logFibre,add_sub_cancel_left,smul_eq_mul,mul_comm] using h

#check Complex.hasSum_taylorSeries_on_ball
#check AnalyticAt.eventually_analyticAt
#check summable_norm_iff
#check tendsto_nhds_unique
#check Q484.Height.sigmaChord_tangent
end
end Q484.HeightGrid
