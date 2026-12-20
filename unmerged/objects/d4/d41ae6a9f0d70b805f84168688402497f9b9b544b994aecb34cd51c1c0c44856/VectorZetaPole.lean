import Q484.HeightFull.ChartSlopeDisc

namespace Q484.HeightFull
open Q484.HeightGrid Filter Topology
set_option maxHeartbeats 1800000

theorem vectorZetaPole {S A X Y ζ : ℂ → ℂ} (d : SlopeDisc S A X Y ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = ζ z - 1 / (-2 * X z / Y z) := by
  have reg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), S z ≠ 0 := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.mp d.one).eventually_ne one_ne_zero]
      with z hz
    intro e
    exact hz (by simp [slope_def_field,d.zero,e])
  obtain ⟨w,hw⟩ := reg.exists
  have ds : Differentiable ℂ S := by
    intro u
    by_cases h : S u = 0
    · exact differentiableAt_of_deriv_ne_zero (simple u h)
    exact (d.ds u trivial h).differentiableAt
  have da : Differentiable ℂ A := by
    have e : A = fun z => (S (w+z)*S (w-z) + A w*S z^2) / S w^2 := by
      funext z
      rw [d.diff w trivial z trivial]
      field_simp
      <;> ring
    rw [e]
    fun_prop
  have a0 : A 0 = 1 := by
    have h := d.diff w trivial 0 trivial
    simp only [add_zero,sub_zero,d.zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,sub_zero] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 hw)
    rw [mul_one,← h,pow_two]
  have nz : A 0 ≠ 0 := by rw [a0]; exact one_ne_zero
  refine ⟨fun z => deriv A z / (2*A z),
    (da.analyticAt 0).deriv.div (analyticAt_const.mul (da.analyticAt 0))
      (mul_ne_zero two_ne_zero nz), ?_⟩
  filter_upwards [reg, ((da 0).continuousAt.eventually_ne nz).filter_mono nhdsWithin_le_nhds]
    with z hz ha
  have he : A =ᶠ[𝓝 z] fun q => X q*S q^2 := by
    filter_upwards [(ds z).continuousAt.eventually_ne hz] with q hq
    exact d.coord q trivial hq
  have hd := ((d.dx z trivial hz).mul ((d.ds z trivial hz).pow 2)).deriv
  have hx : X z ≠ 0 := left_ne_zero_of_mul (show X z*S z^2 ≠ 0 by rwa [← d.coord z trivial hz])
  rw [he.deriv_eq]
  change deriv (X * S ^ 2) z / (2 * A z) = _
  rw [hd, Pi.pow_apply, d.coord z trivial hz, one_div, inv_div]
  field_simp
  <;> ring

#print axioms vectorZetaPole
end Q484.HeightFull


