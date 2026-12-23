import Q484.Height.BernardiShrink

namespace Q484.Height
open Topology

theorem u13_formal_kernel {E G : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    [AddCommGroup G] (p : ℕ) [Fact p.Prime] (loc : G →+ E)
    (component reductionKernel : AddSubgroup E)
    (hred : reductionKernel ≤ component) (hop : IsOpen (reductionKernel : Set E))
    (z : E → ℚ_[p]) (hz : ContinuousAt z 0) (hz0 : z 0 = 0)
    {radius : ℝ} (hr : 0 < radius) (estimate : E → Prop)
    (hlocal : ∀ x ∈ reductionKernel, ‖z x‖ < radius → estimate x) :
    ∃ U : AddSubgroup E, IsOpen (U : Set E) ∧ U ≤ reductionKernel ∧ U ≤ component ∧
      (∀ x ∈ U, ‖z x‖ < radius ∧ estimate x) ∧
      ∀ P ∈ U.comap loc, loc P ∈ reductionKernel ∧ estimate (loc P) := by
  have hd : {x : E | ‖z x‖ < radius} ∈ 𝓝 (0 : E) :=
    hz.norm (gt_mem_nhds (by simpa only [hz0, norm_zero] using hr : ‖z 0‖ < radius))
  obtain ⟨U,hu,hs⟩ := bernardi_shrink
    (Filter.inter_mem (hop.mem_nhds reductionKernel.zero_mem) hd)
  have hk : U ≤ reductionKernel := fun _ hx => (hs hx).1
  refine ⟨U,hu,hk,hk.trans hred,?_,?_⟩
  · intro x hx
    exact ⟨(hs hx).2,hlocal x (hk hx) (hs hx).2⟩
  · intro P hP
    change loc P ∈ U at hP
    exact ⟨hk hP,hlocal _ (hk hP) (hs hP).2⟩
end Q484.Height
