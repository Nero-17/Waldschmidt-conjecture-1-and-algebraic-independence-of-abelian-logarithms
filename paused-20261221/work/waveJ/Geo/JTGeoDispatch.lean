import JSGeoArchError
open NumberField
namespace Q484.Refs25

theorem multiplier_real_part_nonzero {K : Type} [Field K] [NumberField K]
    (w₀ : InfinitePlace K) (hm : w₀.mult = 2)
    (ξ : K) (T : InfinitePlace K → ℂ) (r : InfinitePlace K → ℝ)
    (h₀ : ‖w₀.embedding ξ - 1 / 2‖ ≤ r w₀)
    (h : ∀ w : InfinitePlace K, w ≠ w₀ → ‖w.embedding ξ‖ ≤ r w)
    (hsmall : (∑ w : InfinitePlace K, (w.mult : ℝ) * r w * ‖T w‖) < |(T w₀).re|) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * (w.embedding ξ * T w).re) ≠ 0 := by
  intro hz
  have herr := (multiplier_real_part_error w₀ hm ξ T r h₀ h).trans_lt hsmall
  rw [hz, zero_sub, abs_neg] at herr
  exact (lt_irrefl _) herr

#print axioms multiplier_real_part_nonzero
end Q484.Refs25
