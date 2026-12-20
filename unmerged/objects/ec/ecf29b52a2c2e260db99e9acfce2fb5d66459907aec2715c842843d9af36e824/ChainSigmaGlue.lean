import Q484.SingleCrystal.ChainSigmaDiskUnique

namespace Q484.Height.FW
open Q484.Crystal Metric Filter
open scoped Topology

theorem chainSigmaGlue (p : PeriodPair)
    (disks : ∀ r : ℝ, 0 < r → ∃ S : ℂ → ℂ,
      DifferentiableOn ℂ S (ball 0 r) ∧ deriv S 0 = 1 ∧
      (∀ z ∈ ball (0:ℂ) r, S z = 0 ↔ z ∈ p.lattice) ∧
      ∀ z ∈ ball (0:ℂ) r, z ∉ p.lattice → deriv S z = tracePeriodZeta p z * S z) :
    ∃ S : ℂ → ℂ, Differentiable ℂ S ∧ deriv S 0 = 1 ∧
      (∀ z, S z = 0 ↔ z ∈ p.lattice) ∧
      ∀ z ∉ p.lattice, deriv S z / S z = tracePeriodZeta p z := by
  classical
  choose f hf using disks
  have disk (r : ℝ) (hr : 0 < r) : ChainSigmaDisk p r (f r hr) := hf r hr
  have pos (z : ℂ) : 0 < ‖z‖ + 1 := by positivity
  have mem (z : ℂ) : z ∈ ball (0:ℂ) (‖z‖ + 1) := by simp
  let S := fun z : ℂ => f (‖z‖ + 1) (pos z) z
  have agree (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : z ∈ ball (0:ℂ) r) :
      S z = f r hr z := by
    rcases le_total (‖z‖ + 1) r with h | h
    · exact chainSigmaDiskUnique (pos z) h (disk _ (pos z)) (disk _ hr) (mem z)
    · exact (chainSigmaDiskUnique hr h (disk _ hr) (disk _ (pos z)) hz).symm
  have near (z : ℂ) : S =ᶠ[𝓝 z] f (‖z‖ + 1) (pos z) := by
    filter_upwards [isOpen_ball.mem_nhds (mem z)] with w hw
    exact agree _ _ w hw
  refine ⟨S, fun z => ?_, (near 0).deriv_eq.trans (disk _ (pos 0)).2.1,
    fun z => (disk _ (pos z)).2.2.1 z (mem z), fun z hz => ?_⟩
  · exact ((disk _ (pos z)).1.differentiableAt (isOpen_ball.mem_nhds (mem z))).congr_of_eventuallyEq
      (near z)
  · rw [(near z).deriv_eq, (disk _ (pos z)).2.2.2 z (mem z) hz]
    exact mul_div_cancel_right₀ _ (mt ((disk _ (pos z)).2.2.1 z (mem z)).mp hz)

#print axioms chainSigmaGlue
end Q484.Height.FW
