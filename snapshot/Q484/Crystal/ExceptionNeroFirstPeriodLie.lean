import Q484.HeightComplex.MarkedZetaPrincipal

namespace Q484.Crystal.NeroFirstCopy
open Filter Topology Q484.HeightGrid Q484.HeightFull.MarkedArchClassical
open scoped Classical
set_option maxHeartbeats 2000000

noncomputable def firstRegular (ζ X Y : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else -ζ z - Y z / (2 * X z)

theorem firstRegular_deriv {S U X Y ζ : ℂ → ℂ}
    (d : SlopeDisc S U X Y ζ ⊤) (diff : Differentiable ℂ S) (hu : Continuous U)
    (dz : ∀ q, S q ≠ 0 → HasDerivAt ζ (-X q) q) :
    HasDerivAt (firstRegular ζ X Y) 0 0 := by
  have hs : Tendsto (fun z => S z / z) (𝓝[≠] 0) (𝓝 1) := by
    apply (hasDerivAt_iff_tendsto_slope.mp d.one).congr'
    exact Eventually.of_forall fun z => by simp [slope_def_field,d.zero]
  have nz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), S z ≠ 0 := by
    filter_upwards [hs.eventually_ne one_ne_zero] with z hz
    exact fun h => hz (by simp [h])
  obtain ⟨q,hq⟩ := nz.exists
  have h0 : U 0 = 1 := by
    have h := d.diff q (by trivial) 0 (by trivial)
    simp only [add_zero,sub_zero,d.zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 hq)
    rw [mul_one, ← h, pow_two]
  have hx : Tendsto (fun z => X z * z^2) (𝓝[≠] 0) (𝓝 1) := by
    have ht : Tendsto U (𝓝[≠] 0) (𝓝 1) := by
      rw [← h0]
      exact hu.continuousAt.continuousWithinAt
    have h := ht.div (hs.pow 2) (by simp)
    rw [one_pow, div_one] at h
    apply h.congr'
    filter_upwards [nz, self_mem_nhdsWithin] with z hz hn
    have hne : z ≠ 0 := hn
    change U z / (S z / z)^2 = _
    rw [d.coord z (by trivial) hz]
    field_simp
  have hr : Tendsto (fun z => z * ζ z) (𝓝[≠] 0) (𝓝 1) := by
    simpa using residue_logDeriv diff 0 d.zero (by rw [d.one.deriv]; exact one_ne_zero)
      ζ (fun z hz => by rw [(d.ds z (by trivial) hz).deriv, mul_div_cancel_right₀ _ hz])
  have ht : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hq' : HasDerivAt (fun z => ζ (z+q)) (-X q) 0 := by
    have hh : HasDerivAt ζ (-X q) (0+q) := by simpa using dz q hq
    have hc := hh.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).add_const q)
    rw [mul_one] at hc
    exact hc
  have hslope : Tendsto (fun z => (ζ (z+q) - ζ q)/z) (𝓝[≠] 0) (𝓝 (-X q)) := by
    apply (hasDerivAt_iff_tendsto_slope.mp hq').congr'
    exact Eventually.of_forall fun z => by simp [slope_def_field]
  have hlim := hslope.neg.add
    (((((hslope.mul (ht.pow 2)).sub hr).mul_const (X q)).sub
      (ht.mul_const (Y q / 2))).div hx one_ne_zero)
  have hzero : - -X q + (((-X q * 0^2 - 1) * X q - 0 * (Y q / 2)) / 1) = 0 := by ring
  rw [hzero] at hlim
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply hlim.congr'
  have hh : Tendsto (fun z : ℂ => S (z+q)) (𝓝[≠] 0) (𝓝 (S q)) := by
    simpa [Function.comp_def] using (diff.continuous.tendsto (0+q)).comp (ht.add_const q)
  filter_upwards [nz, hh.eventually_ne hq, hx.eventually_ne one_ne_zero,
    self_mem_nhdsWithin] with z hz hzq hxz hn
  have hne : z ≠ 0 := hn
  have hxne : X z ≠ 0 := left_ne_zero_of_mul hxz
  have cross := d.cross (u := z) (v := q) (by trivial) (by trivial) hz hq hzq
  simp [Pi.div_apply,slope_def_field,firstRegular,hne]
  rw [show Y z = (ζ (z+q) - ζ z - ζ q) * (2*(X z-X q)) + Y q from
    (sub_eq_iff_eq_add.mp cross.symm)]
  field_simp
  <;> ring

theorem firstPeriodLie {S U X Y ζ : ℂ → ℂ}
    (d : SlopeDisc S U X Y ζ ⊤) (diff : Differentiable ℂ S) (hu : Continuous U)
    (dz : ∀ q, S q ≠ 0 → HasDerivAt ζ (-X q) q) :
    HasFDerivAt (fun p : ℂ × ℂ => p.2 + firstRegular ζ X Y p.1)
      (ContinuousLinearMap.snd ℂ ℂ ℂ) (0 : ℂ × ℂ) := by
  have h₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℂ ℂ ℂ) (0 : ℂ × ℂ) :=
    hasFDerivAt_fst
  have h₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℂ ℂ ℂ) (0 : ℂ × ℂ) :=
    hasFDerivAt_snd
  have h₃ : HasFDerivAt (firstRegular ζ X Y) (0 : ℂ →L[ℂ] ℂ)
      (Prod.fst (0 : ℂ × ℂ)) := by
    simpa using (firstRegular_deriv d diff hu dz).hasFDerivAt
  have h := h₃.comp (0 : ℂ × ℂ) h₁
  have hh := h₂.add h
  simp [Function.comp_def] at hh
  exact hh

end Q484.Crystal.NeroFirstCopy
