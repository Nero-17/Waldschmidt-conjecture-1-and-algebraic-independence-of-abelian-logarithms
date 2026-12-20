import Q484.HeightFull.VectorChordAnalytic
namespace Q484.HeightFull
open Q484.HeightGrid Filter Topology
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency true
variable {S A X Y ζ : ℂ → ℂ} (d : SlopeDisc S A X Y ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
include d simple

theorem markedUnitOriginParam (x : ℂ) (hx : S x = 0) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a x ∧ a x = 1 ∧
      ∀ᶠ z in 𝓝[≠] x, Y z ≠ 0 ∧ -2 * X z / Y z = a z * (z-x) := by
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

  have off (y : ℂ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), S (z+y) ≠ 0 := by
    by_cases h : S y = 0
    · have ht : HasDerivAt (fun z : ℂ => S (z+y)) (deriv S y) 0 := by
        simpa [Function.comp_def] using! ((ds (0+y)).hasDerivAt.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).add_const y))
      filter_upwards [(hasDerivAt_iff_tendsto_slope.mp ht).eventually_ne (simple y h)] with z hz
      intro e
      exact hz (by simp [slope_def_field,h,e])
    · have hh : Tendsto (fun z : ℂ => z+y) (𝓝 (0 : ℂ)) (𝓝 y) := by
        simpa using (show Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0) from tendsto_id).add (tendsto_const_nhds (x := y))
      exact (hh.eventually ((ds y).continuousAt.eventually_ne h)).filter_mono nhdsWithin_le_nhds
  have ax : A x ≠ 0 := by
    obtain ⟨t,ht,ht'⟩ := ((off x).and (off (-x))).exists
    intro h
    have e := d.diff t trivial x trivial
    rw [hx,h] at e
    apply mul_ne_zero ht ht'
    rw [← sub_eq_add_neg,e]
    ring
  let B := fun z => deriv A z * S z - 2 * A z * deriv S z
  have ab : AnalyticAt ℂ B x :=
    ((da.analyticAt x).deriv.mul (ds.analyticAt x)).sub
      ((analyticAt_const.mul (da.analyticAt x)).mul (ds.analyticAt x).deriv)
  have nz : B x ≠ 0 := by simp [B,hx,ax,simple x hx]
  refine ⟨fun z => -2 * A z * dslope S x z / B z,
    ((analyticAt_const.mul (da.analyticAt x)).mul ((ds.analyticAt x).dslope x)).div ab nz,?_,?_⟩
  · apply (div_eq_one_iff_eq nz).mpr
    simp [B,hx,dslope]
  have regx : ∀ᶠ z in 𝓝[≠] x, S z ≠ 0 := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.mp (ds x).hasDerivAt).eventually_ne (simple x hx)]
      with z hz
    intro e
    exact hz (by simp [slope_def_field,hx,e])
  filter_upwards [regx,(ab.continuousAt.eventually_ne nz).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with z hz hb hzx
  have he : A =ᶠ[𝓝 z] fun q => X q*S q^2 := by
    filter_upwards [(ds z).continuousAt.eventually_ne hz] with q hq
    exact d.coord q trivial hq
  have hB : B z = Y z * S z ^ 3 := by
    have hd := ((d.dx z trivial hz).mul ((ds z).hasDerivAt.pow 2)).deriv
    unfold B
    rw [he.deriv_eq,d.coord z trivial hz]
    rw [show (fun q => X q * S q ^ 2) = X * S ^ 2 from rfl,hd,Pi.pow_apply]
    ring

  rw [hB] at hb
  have hy := left_ne_zero_of_mul hb
  refine ⟨hy,?_⟩
  have nn : z ≠ x := hzx
  have hh : dslope S x z = S z / (z-x) := by
    simp [dslope,nn,slope_def_field,hx]
  rw [hB,d.coord z trivial hz,hh]
  have n := sub_ne_zero.mpr nn
  field_simp

theorem markedUnitOriginShift (x q : ℂ) (hx : S (x+q) = 0) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a x ∧ a x = 1 ∧
      ∀ᶠ z in 𝓝[≠] x, Y (z+q) ≠ 0 ∧ -2 * X (z+q) / Y (z+q) = a z * (z-x) := by
  obtain ⟨a,ha,ea,ev⟩ := markedUnitOriginParam d simple (x+q) hx
  refine ⟨fun z => a (z+q),ha.comp (f := fun z : ℂ => z+q) (analyticAt_id.add analyticAt_const),ea,?_⟩
  have ht : Tendsto (fun z => z+q) (𝓝[≠] x) (𝓝[≠] (x+q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((show Tendsto (fun z : ℂ => z) (𝓝 x) (𝓝 x) from tendsto_id).add (tendsto_const_nhds (x := q))).mono_left nhdsWithin_le_nhds,by
      filter_upwards [eventually_mem_nhdsWithin] with z hz
      exact fun h => hz (add_right_cancel h)⟩
  filter_upwards [ht.eventually ev] with z hz
  simpa using hz

theorem markedUnitOriginFilled (x q : ℂ) (hx : S (x+q) = 0) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a x ∧ a x = 1 ∧
      ∀ᶠ z in 𝓝 x, 
        (if z = x then 0 else -2 * X (z+q) / Y (z+q)) = a z * (z-x) := by
  obtain ⟨a,ha,ea,ev⟩ := markedUnitOriginShift d simple x q hx
  refine ⟨a,ha,ea,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp ev] with z hz
  by_cases e : z = x
  · simp [e]
  · exact (if_neg e).trans (hz e).2

#print axioms markedUnitOriginFilled
end Q484.HeightFull





