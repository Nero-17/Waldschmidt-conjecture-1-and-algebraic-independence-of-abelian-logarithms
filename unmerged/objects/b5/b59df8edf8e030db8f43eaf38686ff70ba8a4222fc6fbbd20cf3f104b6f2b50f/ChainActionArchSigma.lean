import Q484.SingleCrystal.ChainSigmaGlue
import Q484.SingleCrystal.ChainSigmaDisk
import Q484.SingleCrystal.ChainSigmaDiskProduct
import Q484.SingleCrystal.ChainSigmaShiftEntire
import Q484.SingleCrystal.ChainSigmaOddEntire
import Q484.HeightFull.ActionArchSigma

namespace Q484.JointCrystal
open Q484.Height.FW Q484.HeightFull Q484.Crystal Filter Topology
theorem chainActionArchSigma : ActionArchSigma := by
  intro p
  have disks (r : ℝ) (hr : 0 < r) :
      ∃ S : ℂ → ℂ, DifferentiableOn ℂ S (Metric.ball 0 r) ∧ deriv S 0 = 1 ∧
        (∀ z ∈ Metric.ball (0:ℂ) r, S z = 0 ↔ z ∈ p.lattice) ∧
        ∀ z ∈ Metric.ball (0:ℂ) r, z ∉ p.lattice → deriv S z = tracePeriodZeta p z * S z := by
    obtain ⟨s,hs,H,hd,h0,hder⟩ := chainSigmaDisk p r hr
    exact chainSigmaDiskProduct p r hr s hs H hd h0 hder
  obtain ⟨S,diff,one,zeros,log⟩ := chainSigmaGlue p disks
  have odd := chainSigmaOddEntire p S diff one zeros log
  have ratio := fun z hz => (log z hz).symm
  refine ⟨S,diff,odd,?_,zeros,ratio,chainSigmaShiftEntire p S diff odd zeros ratio⟩
  have h := (diff 0).hasDerivAt
  rw [one,hasDerivAt_iff_tendsto_slope_zero] at h
  simpa [(zeros 0).mpr (zero_mem _), smul_eq_mul, div_eq_mul_inv, mul_comm] using h
#print axioms chainActionArchSigma
end Q484.JointCrystal
