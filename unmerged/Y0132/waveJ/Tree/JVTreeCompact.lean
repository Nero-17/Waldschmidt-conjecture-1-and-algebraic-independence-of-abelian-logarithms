import JTTreeKernel
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Compactness.Compact

namespace Q484.Curve

variable {V Z : Type*} [AddCommGroup V] [AddCommGroup Z]
  [TopologicalSpace V] [TopologicalSpace Z] [NoncompactSpace V] [CompactSpace Z]

theorem compact_quotient_kernel_nontrivial (q : V →+ Z)
    (hc : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q) :
    Nontrivial q.ker := by
  classical
  by_contra hn
  have hi : Function.Injective q := by
    intro x y he
    have hm : x - y ∈ q.ker := by
      change q (x - y) = 0
      rw [map_sub, he, sub_self]
    have hz : (⟨x - y, hm⟩ : q.ker) = 0 := by
      by_contra hne
      exact hn ⟨⟨_, _, hne⟩⟩
    exact sub_eq_zero.mp (congrArg (fun t : q.ker => (t : V)) hz)
  let e := Equiv.ofBijective q ⟨hi, hs⟩
  have hinv : Continuous e.symm := by
    apply continuous_def.mpr
    intro s h
    have he : e.symm ⁻¹' s = q '' s := by
      change e.symm ⁻¹' s = e '' s
      exact (Equiv.image_eq_preimage_symm e s).symm
    rw [he]
    exact ho s h
  have hcompact : IsCompact (Set.univ : Set V) := by
    simpa only [Set.image_univ, e.symm.surjective.range_eq] using
      (isCompact_univ.image hinv)
  obtain ⟨hnc⟩ := (inferInstance : NoncompactSpace V)
  exact hnc hcompact

theorem compact_quotient_two_point [Module ℚ V] (q : V →+ Z)
    [Module.Free ℤ q.ker] (hc : Continuous q) (ho : IsOpenMap q)
    (hs : Function.Surjective q) :
    ∃ z : Z, z ≠ 0 ∧ (2 : ℕ) • z = 0 := by
  classical
  letI := compact_quotient_kernel_nontrivial q hc ho hs
  let basis := Module.Free.chooseBasis ℤ q.ker
  obtain ⟨x, hx⟩ := exists_ne (0 : q.ker)
  have hi : ∃ i, basis.repr x i ≠ 0 := by
    by_contra! h
    apply hx
    apply basis.repr.injective
    ext i
    simp [h i]
  obtain ⟨i, _⟩ := hi
  exact lattice_two_point q basis i

end Q484.Curve
