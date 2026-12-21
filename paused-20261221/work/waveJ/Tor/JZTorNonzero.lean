import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Uniqueness

open Filter Topology
namespace Q484.Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fwAnalyticNonzeroGerm {U : Set E} {f : E → ℂ}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsPreconnected U)
    (hne : ∃ y ∈ U, f y ≠ 0) {x : E} (hx : x ∈ U) :
    ¬ (f =ᶠ[𝓝 x] fun _ => 0) := by
  intro heq
  obtain ⟨y, hy, hfy⟩ := hne
  have hz : AnalyticOnNhd ℝ (fun _ : E => (0 : ℂ)) U :=
    fun _ _ => analyticAt_const
  exact hfy (hf.eqOn_of_preconnected_of_eventuallyEq hz hU hx heq hy)

theorem fwAnalyticNonzeroInChart {U : Set E} {f : E → ℂ}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsPreconnected U)
    (hne : ∃ y ∈ U, f y ≠ 0) {x : E} (hx : x ∈ U)
    {V : Set E} (hV : V ∈ 𝓝 x) :
    ∃ z ∈ V, f z ≠ 0 := by
  by_contra h
  apply fwAnalyticNonzeroGerm hf hU hne hx
  filter_upwards [hV] with z hz
  exact Classical.byContradiction fun hn => h ⟨z, hz, hn⟩

end Q484.Local
