import Q484.HeightFull.ChartSlopeDisc
namespace Q484.HeightFull
open Q484.HeightGrid Filter Topology
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency true

theorem vectorChordPolynomial {K J : Type} [Field K] [Algebra K ℂ]
    (P : MvPolynomial J K) (x : ℂ → J → ℂ) (z : ℂ)
    (hx : ∀ j, AnalyticAt ℂ (fun u => x u j) z) :
    AnalyticAt ℂ (fun u => MvPolynomial.aeval (x u) P) z := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    exact analyticAt_const
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul_X a j ha =>
    simp only [map_mul,MvPolynomial.aeval_X]
    exact ha.mul (hx j)

variable {S A X Y ζ : ℂ → ℂ} (d : SlopeDisc S A X Y ζ ⊤)

include d in
theorem vectorChordAffine (z : ℂ) (hz : S z ≠ 0) :
    AnalyticAt ℂ X z ∧ AnalyticAt ℂ Y z := by
  have h : {u | S u ≠ 0} ∈ 𝓝 z := (d.ds z trivial hz).continuousAt.eventually_ne hz
  exact ⟨DifferentiableOn.analyticAt
    (fun u hu => (d.dx u trivial hu).differentiableAt.differentiableWithinAt) h,
    DifferentiableOn.analyticAt (fun u hu => (d.dy u trivial hu).differentiableWithinAt) h⟩

include d in
theorem vectorChordInfinity (simple : ∀ w, S w = 0 → deriv S w ≠ 0) :
    ∃ x y : ℂ → ℂ, AnalyticAt ℂ x 0 ∧ AnalyticAt ℂ y 0 ∧ x 0 = 0 ∧ y 0 = 0 ∧
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), Y z ≠ 0 ∧ x z = X z / Y z ∧ y z = 1 / Y z := by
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
  let B := fun z => deriv A z * S z - 2 * A z * deriv S z
  have ab : AnalyticAt ℂ B 0 :=
    ((da.analyticAt 0).deriv.mul (ds.analyticAt 0)).sub
      ((analyticAt_const.mul (da.analyticAt 0)).mul (ds.analyticAt 0).deriv)
  have nz : B 0 ≠ 0 := by simp [B,d.zero,a0,d.one.deriv]
  refine ⟨fun z => A z * S z / B z,fun z => S z ^ 3 / B z,
    ((da.analyticAt 0).mul (ds.analyticAt 0)).div ab nz,
    ((ds.analyticAt 0).pow 3).div ab nz, by simp [d.zero],by simp [d.zero],?_⟩
  filter_upwards [reg,(ab.continuousAt.eventually_ne nz).filter_mono nhdsWithin_le_nhds]
    with z hz hb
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
  refine ⟨hy,?_,?_⟩
  · rw [hB,d.coord z trivial hz]
    field_simp
  · rw [hB]
    field_simp

#print axioms vectorChordInfinity
#print axioms vectorChordPolynomial
end Q484.HeightFull
