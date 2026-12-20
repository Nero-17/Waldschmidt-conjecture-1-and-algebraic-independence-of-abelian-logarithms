import Q484.HeightFull.ShortDerivative
import Q484.HeightFull.ShortForm
namespace Q484.Height
open PowerSeries Filter Topology Q484.HeightDisk Q484.HeightGrid
variable {σ A x y ζ : ℂ → ℂ}
noncomputable section
set_option maxHeartbeats 1800000

def shortLog (σ : ℂ → ℂ) (q : ℂ) := Complex.log (dslope σ 0 q)
def shortLogSeries (σ : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => iteratedDeriv n (shortLog σ) 0 / n.factorial)
def shortLaurent (σ : ℂ → ℂ) : PowerSeries ℂ :=
  1 - X^2 * derivative (derivative (shortLogSeries σ))

theorem shortLaurent_zero (σ : ℂ → ℂ) : coeff 0 (shortLaurent σ) = 1 := by
  simp [shortLaurent,coeff_zero_eq_constantCoeff]

theorem shortLaurent_one (σ : ℂ → ℂ) : coeff 1 (shortLaurent σ) = 0 := by
  rw [shortLaurent,map_sub,sq,mul_assoc,coeff_succ_X_mul]
  simp [coeff_zero_eq_constantCoeff]

theorem short_sigma_near (d : SlopeDisc σ A x y ζ ⊤) :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), σ q ≠ 0 := by
  filter_upwards [(hasDerivAt_iff_tendsto_slope.mp d.one).eventually_ne one_ne_zero] with q hq
  intro e
  exact hq (by simp [slope_def_field,d.zero,e])

theorem short_sigma_analytic (d : SlopeDisc σ A x y ζ ⊤) : AnalyticAt ℂ σ 0 := by
  obtain ⟨U,hU,ho,hzU⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (short_sigma_near d))
  refine DifferentiableOn.analyticAt ?_ (ho.mem_nhds hzU)
  intro w hw
  by_cases h : w = 0
  · subst w
    exact d.one.differentiableAt.differentiableWithinAt
  exact (d.ds w trivial (hU hw h)).differentiableAt.differentiableWithinAt

theorem shortLog_analytic (d : SlopeDisc σ A x y ζ ⊤) : AnalyticAt ℂ (shortLog σ) 0 :=
  ((short_sigma_analytic d).dslope 0).clog (by rw [dslope_same,d.one.deriv]; simp)

theorem shortLog_series (d : SlopeDisc σ A x y ζ ⊤) :
    ShortSeries (shortLogSeries σ) (fun q => Complex.log (σ q / q)) := by
  have hs := hasFPowerSeriesAt_iff.mp (shortLog_analytic d).hasFPowerSeriesAt
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hn
  change z ≠ 0 at hn
  simp only [zero_add,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul] at hz
  have ht : HasSum (fun n => coeff n (shortLogSeries σ) * z^n) (shortLog σ z) := by
    simp only [shortLogSeries,coeff_mk]
    exact hz.congr_fun fun n => mul_comm _ _
  exact ⟨ht.summable.norm,ht.tsum_eq.trans (by simp [shortLog,dslope_of_ne σ hn,slope_def_field,d.zero])⟩

theorem shortLaurent_series (d : SlopeDisc σ A x y ζ ⊤)
    (hz : ∀ᶠ q in 𝓝[≠] (0 : ℂ), HasDerivAt ζ (-x q) q) :
    ShortSeries (shortLaurent σ) (fun q => q^2*x q) := by
  have slit := ((short_sigma_analytic d).dslope 0).continuousAt.eventually
    (Complex.isOpen_slitPlane.eventually_mem
      (show dslope σ 0 0 ∈ Complex.slitPlane by rw [dslope_same,d.one.deriv];simp))
  have h₁ := (shortLog_series d).deriv_of (g := fun q => ζ q - q⁻¹) (by
    filter_upwards [short_sigma_near d,slit.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with q hq hsl hn
    change q ≠ 0 at hn
    simp only [dslope_of_ne σ hn,slope_def_field,d.zero,sub_zero] at hsl
    convert (((d.ds q trivial hq).fun_div (hasDerivAt_id' q) hn).clog hsl) using 1
    field_simp
    <;> ring)
  have h₂ := h₁.deriv_of (g := fun q => -x q + 1/q^2) (by
    filter_upwards [hz,self_mem_nhdsWithin] with q hq hn
    change q ≠ 0 at hn
    convert hq.sub ((hasDerivAt_id' q).fun_inv hn) using 1
    <;> simp [Pi.sub_def,div_eq_mul_inv])
  have h := (ShortSeries.const 1).sub ((ShortSeries.X_pow 2).mul h₂)
  rw [map_one] at h
  filter_upwards [h,self_mem_nhdsWithin] with q hq hn
  change q ≠ 0 at hn
  exact ⟨hq.1,hq.2.trans (by field_simp; ring)⟩

#print axioms shortLaurent_series
end
end Q484.Height
