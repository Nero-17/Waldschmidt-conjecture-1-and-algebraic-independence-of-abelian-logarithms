import Q484.JointCrystal.Entry75EdgeExpr
namespace Q484.JointCrystal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
theorem entry75LegendreEdge (a b η : ℂ) (H : ℂ → ℂ)
    (h : ∀ t : ℝ, t ∈ Set.Icc (-1/2) (1/2) →
      let z := -a/2 + t*b
      z ≠ 0 ∧ z+a ≠ 0 ∧ -(z+a)/z ∈ Complex.slitPlane ∧
        ∃ u : ℂ, HasDerivAt H (u-z⁻¹) z ∧ HasDerivAt H (u+η-(z+a)⁻¹) (z+a)) :
    entry75EdgeExpr a b η H (1/2) = entry75EdgeExpr a b η H (-1/2) := by
  have hd : ∀ t ∈ Set.uIcc (-1/2 : ℝ) (1/2),
      HasDerivAt (entry75EdgeExpr a b η H) (0 : ℂ) t := by
    rw [Set.uIcc_of_le (by norm_num : (-1/2 : ℝ) ≤ 1/2)]
    intro t ht
    let z := -a/2 + t*b
    obtain ⟨hz,ha,hs,u,hu,hv⟩ := h t ht
    change z ≠ 0 at hz
    change z+a ≠ 0 at ha
    have d := hasDerivAt_id' z
    have da := d.add_const a
    have dl := (da.neg.div d hz).clog hs
    have de : HasDerivAt (fun w : ℂ =>
        H (w+a) - H w + Complex.log (-(w+a)/w) - η*w) 0 z := by
      have eq : (0 : ℂ) = (u+η-(z+a)⁻¹)*1 - (u-z⁻¹) +
        ((-1*z - -(z+a)*1)/z^2) / (-(z+a)/z) - η*1 := by
        field_simp
        ring
      rw [eq]
      exact (((hv.comp z da).sub hu).add dl).sub (d.const_mul η)
    have dt := ((hasDerivAt_id' (t : ℂ)).mul_const b).const_add (-a/2)
    simpa only [zero_mul, Function.comp_def, entry75EdgeExpr] using
      (de.comp (t : ℂ) dt).comp_ofReal
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) MeasureTheory.volume (-1/2) (1/2))
  exact sub_eq_zero.mp (by simpa using he.symm)
end Q484.JointCrystal
