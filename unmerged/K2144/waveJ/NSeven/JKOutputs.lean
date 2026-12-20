import Mathlib

open Filter Topology
namespace Q484.AddGauss

theorem n7_exp_from_local_log {V G : Type*}
    [AddCommGroup V] [TopologicalSpace V] [ContinuousAdd V]
    [AddCommGroup G] [TopologicalSpace G] [ContinuousAdd G]
    (logChart : OpenPartialHomeomorph G V)
    (hmem : (0 : G) ∈ logChart.source) (hz : logChart 0 = 0)
    (hlog : ∀ᶠ z in 𝓝 (0 : G × G),
      logChart (z.1 + z.2) = logChart z.1 + logChart z.2) :
    ContinuousAt logChart.symm 0 ∧ logChart.symm 0 = 0 ∧
    ∀ᶠ z in 𝓝 (0 : V × V),
      logChart.symm (z.1 + z.2) = logChart.symm z.1 + logChart.symm z.2 := by
  have ht : (0 : V) ∈ logChart.target := hz ▸ logChart.map_source hmem
  have h0 : logChart.symm 0 = 0 := by
    rw [← hz, logChart.left_inv hmem]
  have hc := logChart.symm.continuousAt ht
  refine ⟨hc,h0,?_⟩
  have he : Tendsto logChart.symm (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,h0] using hc
  have left : Tendsto (fun z : V × V => z.1) (𝓝 0) (𝓝 0) :=
    continuous_fst.tendsto (0 : V × V)
  have right : Tendsto (fun z : V × V => z.2) (𝓝 0) (𝓝 0) :=
    continuous_snd.tendsto (0 : V × V)
  have pair : Tendsto (fun z : V × V => (logChart.symm z.1,logChart.symm z.2))
      (𝓝 0) (𝓝 0) := (he.comp left).prodMk_nhds (he.comp right)
  have sum : Tendsto (fun z : V × V => logChart.symm z.1 + logChart.symm z.2)
      (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def,zero_add] using (he.comp left).add (he.comp right)
  filter_upwards [pair.eventually hlog, sum.eventually (logChart.open_source.eventually_mem hmem),
    left.eventually (logChart.open_target.eventually_mem ht),
    right.eventually (logChart.open_target.eventually_mem ht)] with z hadd hs hl hr
  change logChart (logChart.symm z.1 + logChart.symm z.2) =
    logChart (logChart.symm z.1) + logChart (logChart.symm z.2) at hadd
  rw [logChart.right_inv hl, logChart.right_inv hr] at hadd
  rw [← hadd, logChart.left_inv hs]

end Q484.AddGauss
