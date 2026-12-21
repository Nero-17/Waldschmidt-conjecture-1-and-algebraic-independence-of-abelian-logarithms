import JVTreeCompact
import JUTreeFree

namespace Q484.Curve

theorem compact_quotient_finite_period_two_point {V Z : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup Z]
    [TopologicalSpace V] [TopologicalSpace Z] [NoncompactSpace V] [CompactSpace Z]
    (q : V →+ Z) [Module.Finite ℤ q.ker]
    (hc : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q) :
    ∃ z : Z, z ≠ 0 ∧ (2 : ℕ) • z = 0 := by
  letI := compact_quotient_kernel_nontrivial q hc ho hs
  exact finite_period_two_point q

end Q484.Curve
