import Ball
import BallNormalization

namespace Q484.Refs25
open NumberField Q484.Local Module
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem finiteBallRadius_recover (v : FinitePlace K) (t : ℝ) (ht : 0 < t) :
    (t ^ groupRankDegree v) ^ (groupRankDegree v)⁻¹ = t := by
  rw [← Real.rpow_mul ht.le, mul_inv_cancel₀ (groupRankDegree_pos v).ne', Real.rpow_one]

theorem finiteBallAbs_recover (v : FinitePlace K) (b : K) (hb : b ≠ 0) :
    (groupRankAbs v b) ^ groupRankDegree v = v b := by
  unfold groupRankAbs
  have hnonneg : 0 ≤ v b := (v.val.pos hb).le
  rw [← Real.rpow_mul hnonneg, inv_mul_cancel₀ (groupRankDegree_pos v).ne',
    Real.rpow_one]

theorem weighted_of_fanWan52 (h : FanWan52) : FanWanWeighted := by
  intro F _ _ s center ρ c r hv hc hr hsum
  have hpos : ∀ v ∈ s, 0 < ρ v := by
    intro v hvs
    obtain ⟨b,hb,he⟩ := hv v hvs
    rw [← he]
    exact Real.rpow_pos_of_pos (v.val.pos hb) _
  obtain ⟨x,hout,hin,hw⟩ := h F s center (fun v => ρ v ^ groupRankDegree v) c r (by
    intro v hvs
    obtain ⟨b,hb,he⟩ := hv v hvs
    exact ⟨b,hb,by rw [← he, finiteBallAbs_recover v b hb]⟩) hc hr (by
      apply (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
      rw [add_div, Finset.sum_div, Finset.sum_div]
      apply hsum.trans
      apply le_of_eq
      congr 1
      · apply Finset.sum_congr rfl
        intro w _
        rw [Real.logb, mul_div_assoc]
      · apply Finset.sum_congr rfl
        intro v hvs
        have hp := hpos v hvs
        simpa only [finiteBallRadius_recover v _ hp] using
          finiteBallWeight v (ρ v ^ groupRankDegree v) (Real.rpow_pos_of_pos hp _))
  refine ⟨x, ?_, ?_, hw⟩
  · intro v hvs
    simpa only [Real.one_rpow] using (finiteBallClosed v x 1 zero_le_one).mpr (hout v hvs)
  · intro v hvs
    have hp := hpos v hvs
    simpa only [finiteBallRadius_recover v _ hp] using
      (finiteBallClosed v (x - center v) (ρ v ^ groupRankDegree v)
        (Real.rpow_pos_of_pos hp _).le).mpr (hin v hvs)

end Q484.Refs25
