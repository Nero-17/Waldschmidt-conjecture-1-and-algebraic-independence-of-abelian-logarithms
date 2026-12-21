import JVTreeCompact

namespace Q484.Curve

theorem open_quotient_period {V Z : Type*}
    [AddCommGroup V] [AddCommGroup Z] [TopologicalSpace V] [TopologicalSpace Z]
    [NoncompactSpace V] [CompactSpace Z]
    (q : V →+ Z) (hc : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q) :
    ∃ x : V, x ≠ 0 ∧ q x = 0 := by
  letI : Nontrivial q.ker := compact_quotient_kernel_nontrivial q hc ho hs
  obtain ⟨x, hx⟩ := exists_ne (0 : q.ker)
  exact ⟨x.val, fun h => hx (Subtype.ext h), x.property⟩

end Q484.Curve
