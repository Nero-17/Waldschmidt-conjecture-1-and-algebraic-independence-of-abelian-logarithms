import Mathlib
namespace Q484.Height
open Filter Topology

theorem rankAnalyticPole (X₀ Y₀ U : ℂ → ℂ) (hu : AnalyticAt ℂ U 0) (hu0 : U 0 = 1)
    (hx : ∀ᶠ z in 𝓝[≠] (0:ℂ), U z = X₀ z * z^2)
    (hd : ∀ᶠ z in 𝓝[≠] (0:ℂ), HasDerivAt X₀ (Y₀ z) z) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧ V 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), V z = Y₀ z * z^3 := by
  refine ⟨fun z => z * deriv U z - 2 * U z,?_,?_,?_⟩
  · exact (analyticAt_id.mul hu.deriv).sub (analyticAt_const.mul hu)
  · norm_num [hu0]
  filter_upwards [eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp hx)
      |>.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,hd,hx] with z he hz hY hX
  have eq : U =ᶠ[𝓝 z] fun w => X₀ w * w^2 := by
    filter_upwards [he,isOpen_compl_singleton.mem_nhds hz] with w hw hn
    exact hw hn
  have d := (hY.mul ((hasDerivAt_id' z).pow 2)).congr_of_eventuallyEq eq
  rw [d.deriv,hX]
  simp only [Pi.pow_apply]
  ring

#print axioms rankAnalyticPole
end Q484.Height
