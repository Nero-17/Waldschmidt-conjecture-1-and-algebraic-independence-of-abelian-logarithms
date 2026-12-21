import Q484.Scales.Simultaneous
import Q484.TraceFull.FloorScale

namespace Q484.Scales.PaperScale
open Filter Asymptotics Q484.Main
open scoped Topology

/-- The auxiliary degree can be chosen for the sequence of all positive sizes. -/
theorem identity_scale : ∃ D, PaperScale id D := by
  let f := fun m : ℕ => Real.log (smoothR m)
  let g := fun m : ℕ => Real.log (m:ℝ)
  let a := fun m => Real.sqrt (f m * g m)
  have hf : Tendsto f atTop atTop := Real.tendsto_log_atTop.comp smooth_top
  have hg : Tendsto g atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ha : Tendsto a atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hf.atTop_mul_atTop₀ hg)
  have both (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop,
      ‖f i‖ ≤ ε * ‖a i‖ ∧ ‖a i‖ ≤ ε * ‖g i‖ := by
    filter_upwards [hf.eventually (eventually_gt_atTop 0),
      hg.eventually (eventually_gt_atTop 0),
      smooth_log_nat.def (show 0 < ε^2 by positivity)] with i hi hj h
    change ‖f i‖ ≤ ε^2 * ‖g i‖ at h
    have ha' : 0 ≤ a i := Real.sqrt_nonneg _
    have he : a i ^ 2 = f i * g i := Real.sq_sqrt (mul_nonneg hi.le hj.le)
    simp only [Real.norm_eq_abs, abs_of_pos hi, abs_of_pos hj, abs_of_nonneg ha'] at h ⊢
    constructor
    · apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, he]
      nlinarith [mul_le_mul_of_nonneg_left h hi.le]
    · apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, he]
      nlinarith [mul_le_mul_of_nonneg_right h hj.le]
  refine ⟨_,Q484.TraceFull.floor_scale (M := id) (D := fun i => Real.exp (a i))
    tendsto_id (Real.tendsto_exp_atTop.comp ha) ?_ ?_⟩
  · simp only [Real.log_exp, id_eq]
    exact isLittleO_iff.mpr fun ε hε => (both ε hε).mono fun _ h => h.1
  · simp only [Real.log_exp, id_eq]
    exact isLittleO_iff.mpr fun ε hε => (both ε hε).mono fun _ h => h.2

#print axioms identity_scale
end Q484.Scales.PaperScale
