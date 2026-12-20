import Q484.HeightComplex.MarkedArchLaurent
import Q484.HeightComplex.MarkedChartZeta
namespace Q484.Height.FW
open Filter Topology

theorem markedTaylorDisc (hd : Q484.HeightFull.MarkedArchClassical.classicalZetaDerivative)
    (P : Periods) (u z : ℂ) {r : ℝ} (hr : 0 < r)
    (ha : ∀ k, 4*r ≤ ‖z-u-period P k‖) :
    DifferentiableOn ℂ (fun w => zeta P (z-w)) (Metric.closedBall u (2*r)) ∧
    (∀ᶠ w in 𝓝 u, HasDerivAt (fun w => zeta P (z-w)) (wp P (z-w)) w) := by
  have h (w : ℂ) (hw : w ∈ Metric.closedBall u (2*r)) :
      HasDerivAt (fun w => zeta P (z-w)) (wp P (z-w)) w := by
    have hn : ∀ k, z-w ≠ period P k := by
      intro k he
      have hh := ha k
      rw [← he,show z-u-(z-w) = w-u by ring,← dist_eq_norm] at hh
      linarith [Metric.mem_closedBall.mp hw]
    simpa only [Function.comp_def,neg_mul_neg,mul_one] using
      (hd P _ hn).comp w ((hasDerivAt_id' w).const_sub z)
  exact ⟨fun w hw => (h w hw).differentiableAt.differentiableWithinAt,
    (Metric.closedBall_mem_nhds u (show 0 < 2*r by positivity)).mono h⟩

#check deriv_comp_const_sub
#check iteratedDeriv_neg
end Q484.Height.FW
