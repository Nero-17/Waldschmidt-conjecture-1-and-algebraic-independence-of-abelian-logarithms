import Mathlib
namespace Q484.HeightFull

theorem markedUnitFundamental {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [CompactSpace E] (u : ℂ →+ E) (lattice : ℤ × ℤ →+ ℂ)
    (surj : Function.Surjective u) (op : IsOpenMap u)
    (ker : ∀ z, u z = 0 → ∃ a, z = lattice a) :
    ∃ C : Set ℂ, IsCompact C ∧ ∀ w, ∃ z ∈ C, ∃ a, w = z + lattice a := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun z : ℂ => u '' Metric.ball z 1) (fun _ => op _ Metric.isOpen_ball) (by
      intro y _
      obtain ⟨z, rfl⟩ := surj y
      exact Set.mem_iUnion.mpr ⟨z, z, Metric.mem_ball_self one_pos, rfl⟩)
  refine ⟨⋃ z ∈ s, Metric.closedBall z 1,
    s.finite_toSet.isCompact_biUnion (fun z _ => isCompact_closedBall z 1), ?_⟩
  intro w
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ (u w)))
  obtain ⟨hxs, z, hz, he⟩ := Set.mem_iUnion.mp hx
  obtain ⟨a, ha⟩ := ker (w-z) (by rw [map_sub, he, sub_self])
  exact ⟨z, Set.mem_iUnion₂.mpr ⟨x,hxs,Metric.ball_subset_closedBall hz⟩, a,
    by rw [← ha]; abel⟩

theorem markedUnitPeriodFundamental (L : PeriodPair) (lattice : ℤ × ℤ →+ ℂ)
    (cover : ∀ z ∈ L.lattice, ∃ a, z = lattice a) :
    ∃ C : Set ℂ, IsCompact C ∧ ∀ w, ∃ z ∈ C, ∃ a, w = z + lattice a := by
  refine ⟨_, (ZSpan.fundamentalDomain_isBounded L.basis).isCompact_closure, ?_⟩
  intro w
  have hm : (ZSpan.floor L.basis w : ℂ) ∈ L.lattice := by
    rw [L.lattice_eq_span_range_basis]
    exact (ZSpan.floor L.basis w).property
  obtain ⟨a, ha⟩ := cover _ hm
  refine ⟨ZSpan.fract L.basis w, subset_closure (ZSpan.fract_mem_fundamentalDomain L.basis w), a, ?_⟩
  rw [← ha, ZSpan.fract, sub_add_cancel]

#print axioms markedUnitPeriodFundamental
end Q484.HeightFull
#print axioms Q484.HeightFull.markedUnitFundamental

