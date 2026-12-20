import Q484.HeightFull.SigmaPeriods
namespace Q484.Height.SigmaPeriods
open Filter Topology
variable {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
include h

theorem sigma_unit (x : ℂ) (hx : S x = 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f x ∧ f x = deriv S x ∧ f x ≠ 0 ∧
      ∀ᶠ z in 𝓝 x, S z = f z * (z-x) := by
  refine ⟨dslope S x,(h.diff.analyticAt x).dslope x,dslope_same _ _,?_,?_⟩
  · rw [dslope_same]
    exact h.simple x hx
  · filter_upwards with z
    by_cases he : z = x
    · simp [he,hx]
    rw [dslope_of_ne S he,slope_def_field,hx,sub_zero,div_mul_cancel₀ _ (sub_ne_zero.mpr he)]

theorem sigma_shift_unit (x q : ℂ) (hx : S (x+q) = 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f x ∧ f x = deriv S (x+q) ∧ f x ≠ 0 ∧
      ∀ᶠ z in 𝓝 x, S (z+q) = f z * (z-x) := by
  obtain ⟨f,hf,he,hn,hs⟩ := h.sigma_unit (x+q) hx
  have ha : AnalyticAt ℂ (fun z : ℂ => z+q) x := analyticAt_id.add analyticAt_const
  have comp (g : ℂ → ℂ) (hg : AnalyticAt ℂ g x) (hh : AnalyticAt ℂ f (g x)) :
      AnalyticAt ℂ (f ∘ g) x := hh.comp hg
  refine ⟨fun z => f (z+q),comp _ ha hf,he,hn,?_⟩
  have ht : Tendsto (fun z : ℂ => z+q) (𝓝 x) (𝓝 (x+q)) :=
    (continuousAt_id.add continuousAt_const)
  filter_upwards [ht.eventually hs] with z hz
  simpa only [add_sub_add_right_eq_sub] using hz

#print axioms sigma_unit
#print axioms sigma_shift_unit
end Q484.Height.SigmaPeriods
