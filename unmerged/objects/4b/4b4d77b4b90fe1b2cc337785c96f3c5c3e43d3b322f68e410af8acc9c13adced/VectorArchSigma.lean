import Q484.HeightFull.VectorSigmaBasis
import Q484.HeightFull.VectorSigmaOdd
import Q484.HeightFull.HJetComplexCubic
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid
set_option maxHeartbeats 900000
variable {S : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi)
include h

theorem vectorArchSigma {K : Type} [Field K] [Algebra K ℂ]
    (L : PeriodPair) (odd : ∀ z, S (-z) = -S z)
    (zeros : ∀ z, S z = 0 ↔ z ∈ L.lattice)
    (lat : ∀ z ∈ L.lattice, ∃ a, periods a = z)
    (a₄ a₆ : K)
    (curve : ∀ z ∉ L.lattice, (L.derivWeierstrassP z / 2)^2 =
      L.weierstrassP z ^ 3 + algebraMap K ℂ a₄ * L.weierstrassP z + algebraMap K ℂ a₆) :
    ∃ D : ℂ → ℂ, SlopeDisc S D L.weierstrassP L.derivWeierstrassP
      (fun z => deriv S z / S z) ⊤ ∧ Continuous D ∧
      ∀ z, S z ≠ 0 → deriv L.derivWeierstrassP z =
        6 * L.weierstrassP z ^ 2 - algebraMap K ℂ (-4 * a₄) / 2 := by
  obtain ⟨D,d⟩ := vectorSigmaClassical h L odd zeros lat
  refine ⟨D,d,?_,?_⟩
  · obtain ⟨w,hw⟩ : ∃ w, S w ≠ 0 := by
      by_contra! he
      have hz : S = fun _ => 0 := funext he
      have := h.one
      rw [hz,deriv_const'] at this
      exact zero_ne_one this
    have eq : D = fun z => (S (w+z)*S (w-z) + D w*S z^2) / S w^2 := by
      funext z
      rw [d.diff w trivial z trivial,sub_add_cancel,mul_div_cancel_left₀ _ (pow_ne_zero 2 hw)]
    rw [eq]
    have cs := h.diff.continuous
    exact (((cs.comp (continuous_const.add continuous_id)).mul
      (cs.comp (continuous_const.sub continuous_id))).add
        (continuous_const.mul (cs.pow 2))).div_const _
  · intro z hz
    rw [pow_two]
    refine (d.dy_cubic h.simple (g₃ := algebraMap K ℂ (-4 * a₆)) ?_ hz).deriv
    intro w hw
    simp only [map_mul,map_neg,map_ofNat]
    linear_combination 4 * curve w (mt (zeros w).mpr hw)

#print axioms vectorArchSigma
end Q484.HeightFull
