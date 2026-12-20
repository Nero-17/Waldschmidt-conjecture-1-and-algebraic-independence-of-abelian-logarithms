import Mathlib

namespace Q484.Height
open Filter Topology

theorem rankSigmaPunctured (σ : ℂ → ℂ) (hs : Differentiable ℂ σ)
    (odd : ∀ z, σ (-z) = -σ z) (one : deriv σ 0 = 1) :
    σ 0 = 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), σ z ≠ 0 := by
  have h0 : σ 0 = 0 := by
    have h := odd 0
    rw [neg_zero] at h
    linear_combination h / 2
  refine ⟨h0, ?_⟩
  have hd : HasDerivAt σ 1 0 := one ▸ (hs 0).hasDerivAt
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  filter_upwards [ht.eventually_ne (one_ne_zero : (1 : ℂ) ≠ 0)]
    with z hz
  intro h
  exact hz (by simp [slope_def_field, h, h0])

#print axioms rankSigmaPunctured
end Q484.Height

