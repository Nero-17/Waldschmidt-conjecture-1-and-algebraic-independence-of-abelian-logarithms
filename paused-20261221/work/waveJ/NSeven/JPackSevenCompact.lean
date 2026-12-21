import JPackSevenDominated
open MeasureTheory
namespace Q484.PackSeven

theorem compact_convolution_deriv (ν : Measure ℝ) (φ f : ℝ → ℝ)
    (x : ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hf : Integrable f ν) :
    HasDerivAt (fun t => ∫ y, φ (t-y) * f y ∂ν)
      (∫ y, deriv φ (x-y) * f y ∂ν) x := by
  have bound : ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g →
      ∃ C : ℝ, ∀ t : ℝ, ‖g t‖ ≤ C := by
    intro g hg hgc
    have hcompact : IsCompact (tsupport g) := hgc
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hg.continuousOn
    refine ⟨max C 0, fun t => ?_⟩
    by_cases ht : t ∈ tsupport g
    · exact (hC t ht).trans (le_max_left _ _)
    · have hz : g t = 0 := by
        by_contra hne
        exact ht (subset_closure (show t ∈ Function.support g from hne))
      rw [hz, norm_zero]
      exact le_max_right _ _
  obtain ⟨C, hC⟩ := bound φ hφ.continuous hc
  obtain ⟨D, hD⟩ := bound (deriv φ) (hφ.continuous_deriv le_rfl) hc.deriv
  exact bounded_convolution_deriv ν φ (deriv φ) f x C D
    (fun t => (hφ.differentiable one_ne_zero t).hasDerivAt)
    (hφ.continuous_deriv le_rfl) hC hD hf

end Q484.PackSeven

