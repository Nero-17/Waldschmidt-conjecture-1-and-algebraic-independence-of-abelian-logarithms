import Q484.HeightFull.RankAnalyticTaylor
import Q484.Height.BernardiAnalytic
import Q484.Height.BernardiChartQ

namespace Q484.Height
open Filter Topology PowerSeries Q484.Signed

theorem rankComplexChart (W : WeierstrassCurve.Affine ℤ)
    (X₀ Y₀ U V : ℂ → ℂ) (hu : AnalyticAt ℂ U 0) (hv : AnalyticAt ℂ V 0)
    (hv0 : V 0 ≠ 0)
    (hx : ∀ᶠ z in 𝓝[≠] (0:ℂ), U z = X₀ z * z^2)
    (hy : ∀ᶠ z in 𝓝[≠] (0:ℂ), V z = Y₀ z * z^3)
    (hd : ∀ᶠ z in 𝓝[≠] (0:ℂ), HasDerivAt X₀ (Y₀ z) z)
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ),
      let x := X₀ z - (((W.b₂ : ℚ)/12 : ℚ) : ℂ)
      let E := (bernardiCurve W).map (algebraMap ℚ ℂ)
      (Y₀ z/2)^2 = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆) :
    ∃ a : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℂ)),
      ∀ᶠ z in 𝓝[≠] (0:ℂ), a.t z = (X₀ z - (((W.b₂ : ℚ)/12 : ℚ) : ℂ))*a.w z := by
  let c : ℂ := (((W.b₂ : ℚ)/12 : ℚ) : ℂ)
  let t := fun z : ℂ => -2 * z * (U z - c*z^2) / V z
  let w := fun z : ℂ => -2 * z^3 / V z
  have at' : AnalyticAt ℂ t 0 := by
    unfold t
    fun_prop (disch := assumption)
  have aw : AnalyticAt ℂ w 0 := by
    unfold w
    fun_prop (disch := assumption)
  have nv : ∀ᶠ z in 𝓝 (0:ℂ), V z ≠ 0 := hv.continuousAt.eventually_ne hv0
  have ht : ∀ᶠ z in 𝓝[≠] (0:ℂ), t z = (X₀ z - c)*w z := by
    filter_upwards [hx] with z hz
    unfold t w
    rw [hz]
    ring
  have hw : ∀ᶠ z in 𝓝[≠] (0:ℂ), Y₀ z * w z = -2 := by
    filter_upwards [hy,nv.filter_mono nhdsWithin_le_nhds] with z hz hn
    unfold w
    rw [← mul_div_assoc, div_eq_iff hn,hz]
    ring
  obtain ⟨T,hT⟩ := rank_analytic_taylor t at'
  obtain ⟨R,hR⟩ := rank_analytic_taylor w aw
  have t0 : t 0 = 0 := by simp [t]
  have w0 : w 0 = 0 := by simp [w]
  refine ⟨⟨T,R,t,w,t0,w0,?_,?_⟩,ht⟩
  · filter_upwards [eventually_nhdsWithin_iff.mp hw] with z hz h
    intro e
    have hh := hz h
    rw [e, mul_zero] at hh
    norm_num at hh
  · have dd : ∀ᶠ z in 𝓝[≠] (0:ℂ), deriv t z*w z - t z*deriv w z = -2*w z := by
      filter_upwards [ht, hw, hd, (eventually_nhdsWithin_iff.mp ht).eventually_nhds.filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin,
        aw.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z h hz d heq nz az
      have eq : t =ᶠ[𝓝 z] fun b => (X₀ b-c)*w b := by
        filter_upwards [heq, isOpen_compl_singleton.mem_nhds nz] with b hb nb
        exact hb nb
      have dt := (((d.sub_const c).mul az.differentiableAt.hasDerivAt).congr_of_eventuallyEq eq).deriv
      rw [dt, h]
      linear_combination w z * hz
    filter_upwards [hT,hR,eventually_nhdsWithin_iff.mp ht,eventually_nhdsWithin_iff.mp hw,
      eventually_nhdsWithin_iff.mp he,eventually_nhdsWithin_iff.mp dd] with z ta wa et ew eq ed
    refine ⟨ta.1,wa.1,?_,deriv t z,deriv w z,ta.2,wa.2,?_⟩
    · by_cases h : z = 0
      · simp [h,t0,w0]
      rw [et h]
      have hh := eq h
      dsimp only at hh
      unfold c
      linear_combination - (w z)^3 * hh + (w z * (Y₀ z * w z - 2) / 4) * (ew h)
    · by_cases h : z = 0
      · simp [h,t0,w0]
      exact ed h

end Q484.Height

#print axioms Q484.Height.rankComplexChart
