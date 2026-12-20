import Q484.Height.BernardiShrink

namespace Q484.Height
open Filter Topology

theorem rankFineOpen {G K : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [TotallySeparatedSpace G]
    [AddCommGroup K] [TopologicalSpace K] (e : K → G) (L : G →+ K)
    (he : Filter.map e (𝓝 0) = 𝓝 0) (hl : ∀ᶠ u in 𝓝 0, L (e u) = u) :
    ∃ H : AddSubgroup G, IsOpen (H : Set G) ∧ H.FiniteIndex ∧ Set.InjOn L (H : Set G) := by
  have h : {x : G | e (L x) = x} ∈ 𝓝 (0 : G) := by
    rw [← he, Filter.mem_map]
    exact hl.mono fun u hu => congrArg e hu
  obtain ⟨H, ho, hs⟩ := bernardi_shrink h
  refine ⟨H, ho, AddSubgroup.finiteIndex_iff_finite_quotient.mpr
    (H.quotient_finite_of_isOpen ho), ?_⟩
  intro x hx y hy hxy
  exact (show e (L x) = x from hs hx).symm.trans ((congrArg e hxy).trans (hs hy))

end Q484.Height
#print axioms Q484.Height.rankFineOpen
