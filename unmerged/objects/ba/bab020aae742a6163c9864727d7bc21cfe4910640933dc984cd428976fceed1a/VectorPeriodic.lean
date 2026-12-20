import Mathlib

namespace Q484.HeightFull

theorem vectorPeriodic (L : PeriodPair) (f : ℂ → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ w ∈ L.lattice, ∀ z, f (z+w) = f z) (z : ℂ) : f z = f 0 := by
  have hb : Bornology.IsBounded (Set.range f) := by
    have hc := (ZSpan.fundamentalDomain_isBounded L.basis).isCompact_closure
    apply (hc.image hd.continuous).isBounded.subset
    rintro _ ⟨x,rfl⟩
    refine ⟨ZSpan.fract L.basis x, subset_closure (ZSpan.fract_mem_fundamentalDomain L.basis x), ?_⟩
    have hm : (ZSpan.floor L.basis x : ℂ) ∈ L.lattice := by
      rw [L.lattice_eq_span_range_basis]
      exact (ZSpan.floor L.basis x).property
    simpa only [ZSpan.fract, sub_eq_add_neg] using hp _ (L.lattice.neg_mem hm) x
  exact hd.apply_eq_apply_of_bounded hb z 0

#print axioms vectorPeriodic
end Q484.HeightFull

