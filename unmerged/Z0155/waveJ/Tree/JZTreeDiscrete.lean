import JZTreeLimit
import JZTreeIsolated
import JVTreeCompact

namespace Q484.Curve
open Filter Topology

theorem compact_discrete_two_branch {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NoncompactSpace V]
    [AddCommGroup Z] [TopologicalSpace Z] [CompactSpace Z]
    (q : V →+ Z) (hc : Continuous q) (ho : IsOpenMap q)
    (hs : Function.Surjective q)
    (isolated : ∀ᶠ v in 𝓝 (0 : V), q v = 0 → v = 0) :
    ∃ z : Z, z ≠ 0 ∧ (2 : ℕ) • z = 0 := by
  letI := compact_quotient_kernel_nontrivial q hc ho hs
  obtain ⟨x, hx⟩ := exists_ne (0 : q.ker)
  obtain ⟨u, hu, step, nonzero, lim⟩ :=
    half_period_limit x.val (fun h => hx (Subtype.ext h))
  by_contra h
  have killed (n : ℕ) : q (u n) = 0 := by
    induction n with
    | zero => rw [hu]; exact x.property
    | succ n ih =>
      by_contra hn
      exact h ⟨q (u (n + 1)), hn, by rw [← map_nsmul, step, ih]⟩
  obtain ⟨n, hn⟩ := (kernel_sequence_eventually_zero q isolated u killed lim).exists
  exact nonzero n hn

end Q484.Curve
