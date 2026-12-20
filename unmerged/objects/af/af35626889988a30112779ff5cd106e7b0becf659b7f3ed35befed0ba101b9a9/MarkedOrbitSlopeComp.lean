import Mathlib
namespace Q484.Height
open Filter Topology

theorem markedOrbitSlopeComp {K : Type*} [NormedField K] (f g : K → K)
    (hf : Tendsto (fun z => f z / z) (𝓝[≠] 0) (𝓝 1))
    (hg : Tendsto (fun z => g z / z) (𝓝[≠] 0) (𝓝 1)) :
    Tendsto (fun z => g (f z) / z) (𝓝[≠] 0) (𝓝 1) := by
  have hn : ∀ᶠ z in 𝓝[≠] (0:K), f z ≠ 0 := by
    filter_upwards [hf.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1:K) ≠ 0))] with z hz
    exact fun h => hz (by simp [h])
  have h0 : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
    have hid : Tendsto (fun z : K => z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hm := hf.mul hid
    rw [one_mul] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact div_mul_cancel₀ _ (show z ≠ 0 from hz)
  have ht : Tendsto f (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨h0,hn⟩
  have hm := (hg.comp ht).mul hf
  rw [one_mul] at hm
  refine hm.congr' ?_
  filter_upwards [hn] with z hz
  exact div_mul_div_cancel₀ _ hz _

#print axioms markedOrbitSlopeComp
end Q484.Height
