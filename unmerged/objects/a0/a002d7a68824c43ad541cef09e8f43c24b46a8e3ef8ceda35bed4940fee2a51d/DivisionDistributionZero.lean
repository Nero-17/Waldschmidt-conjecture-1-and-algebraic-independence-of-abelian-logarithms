import Q484.HeightFull.SigmaPeriods

namespace Q484.Height.SigmaPeriods
open Filter Topology
open scoped Classical
noncomputable section
variable {S : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ η)

include h in
theorem regular_zeta_zero (odd : ∀ z, S (-z) = -S z) :
    DifferentiableAt ℂ (fun z => deriv S z / S z - z⁻¹) 0 := by
  let U := dslope S 0
  have analytic (x : ℂ) : AnalyticAt ℂ U x := (h.diff.analyticAt x).dslope 0
  have hu : U 0 = 1 := by simp [U,dslope,h.one]
  have factor (z : ℂ) : S z = z*U z := by
    by_cases hz : z = 0
    · simp [hz,h.zero]
    simp [U,dslope,hz,slope_def_module,h.zero,smul_eq_mul]
    <;> field_simp
  have even (z : ℂ) : U (-z) = U z := by
    by_cases hz : z = 0
    · simp [hz]
    apply mul_left_cancel₀ (neg_ne_zero.mpr hz)
    rw [← factor,odd,factor z,neg_mul]
  have du : deriv U 0 = 0 := by
    have lhs := (analytic (-0)).differentiableAt.hasDerivAt.comp (0:ℂ) (hasDerivAt_id' (0:ℂ)).neg
    have eq := lhs.unique ((analytic 0).differentiableAt.hasDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall even))
    simp only [neg_zero,mul_neg,mul_one] at eq
    linear_combination -(1/2:ℂ)*eq
  apply ((analytic 0).deriv.differentiableAt.div (analytic 0).differentiableAt
    (by rw [hu]; exact one_ne_zero)).congr_of_eventuallyEq
  filter_upwards [(analytic 0).continuousAt.eventually_ne (by rw [hu]; exact one_ne_zero)] with z hz
  change deriv S z / S z - z⁻¹ = deriv U z / U z
  by_cases hzero : z = 0
  · simp [hzero,h.zero,du]
  have eq := (h.diff z).hasDerivAt.unique (((hasDerivAt_id' z).mul
    (analytic z).differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall factor))
  rw [eq,factor z]
  field_simp
  <;> ring

include h in
theorem zeta_translation (a : ℤ × ℤ) (z : ℂ) (hz : S z ≠ 0) :
    deriv S (z+Λ a)/S (z+Λ a) = deriv S z/S z + η a := by
  obtain ⟨k,hk,hs⟩ := h.shift a
  have left := ((h.diff (z + Λ a)).hasDerivAt).comp z ((hasDerivAt_id' z).add_const (Λ a))
  have right := ((((hasDerivAt_id' z).const_mul (η a)).cexp).const_mul k).mul
    (h.diff z).hasDerivAt
  change HasDerivAt (fun x => S (x + Λ a)) _ z at left
  rw [show (fun x => S (x + Λ a)) = _ from funext hs] at left
  have e := left.unique right
  simp only [mul_one] at e
  rw [e,hs]
  have ne := Complex.exp_ne_zero (η a*z)
  field_simp
  <;> ring

end
end Q484.Height.SigmaPeriods
