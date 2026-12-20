import Mathlib

open Filter Topology
namespace Q484.HeightFull

theorem actionArchOdd {S : ℂ → ℂ} (hd : Differentiable ℂ S)
    (ho : ∀ z, S (-z) = -S z) : deriv (deriv S) 0 = 0 := by
  have he : ∀ z, deriv S (-z) = deriv S z := by
    intro z
    have h := (hd (-z)).hasDerivAt.comp z (hasDerivAt_id' z).neg
    have eq : (S ∘ fun x => -x) = -S := funext ho
    rw [eq] at h
    simpa using h.unique (hd z).hasDerivAt.neg
  by_cases h : DifferentiableAt ℂ (deriv S) 0
  · have ht := h.hasDerivAt
    have ht' : HasDerivAt (deriv S) (deriv (deriv S) 0) (-(0 : ℂ)) := by simpa using ht
    have hc := ht'.comp (0 : ℂ) (hasDerivAt_id' (0 : ℂ)).neg
    have eq : (deriv S ∘ fun x => -x) = deriv S := funext he
    rw [eq] at hc
    have hr := hc.unique ht
    rw [mul_neg, mul_one] at hr
    linear_combination -hr / 2
  · exact deriv_zero_of_not_differentiableAt h

theorem actionArchOne {S : ℂ → ℂ} (hz : S 0 = 0)
    (hl : Tendsto (fun z => S z / z) (𝓝[≠] 0) (𝓝 1)) : deriv S 0 = 1 := by
  apply HasDerivAt.deriv
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa [hz, smul_eq_mul, div_eq_mul_inv, mul_comm] using hl

end Q484.HeightFull
#print axioms Q484.HeightFull.actionArchOdd
#print axioms Q484.HeightFull.actionArchOne
