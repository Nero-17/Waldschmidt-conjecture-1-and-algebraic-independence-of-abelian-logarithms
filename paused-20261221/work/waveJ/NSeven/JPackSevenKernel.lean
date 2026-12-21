import Mathlib
open MeasureTheory Filter
open scoped Topology
namespace Q484.PackSeven

theorem convolution_deriv (ν : Measure ℝ) (φ φ' f : ℝ → ℝ)
    (x ε : ℝ) (bound : ℝ → ℝ) (hε : 0 < ε)
    (hφ : ∀ z, HasDerivAt φ (φ' z) z)
    (hm : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (fun y => φ (t-y) * f y) ν)
    (hi : Integrable (fun y => φ (x-y) * f y) ν)
    (hm' : AEStronglyMeasurable (fun y => φ' (x-y) * f y) ν)
    (hb : ∀ᵐ y ∂ν, ∀ t ∈ Metric.ball x ε, ‖φ' (t-y) * f y‖ ≤ bound y)
    (hbi : Integrable bound ν) :
    HasDerivAt (fun t => ∫ y, φ (t-y) * f y ∂ν)
      (∫ y, φ' (x-y) * f y ∂ν) x := by
  have hd : ∀ᵐ y ∂ν, ∀ t ∈ Metric.ball x ε,
      HasDerivAt (fun s => φ (s-y) * f y) (φ' (t-y) * f y) t := by
    filter_upwards with y
    intro t _
    have ht : HasDerivAt (fun s : ℝ => s-y) 1 t := (hasDerivAt_id' t).sub_const y
    simpa only [Function.comp_def, mul_one] using ((hφ (t-y)).comp t ht).mul_const (f y)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t y => φ (t-y) * f y) (F' := fun t y => φ' (t-y) * f y)
    (Metric.ball_mem_nhds x hε) hm hi hm' hb hbi hd).2

end Q484.PackSeven

