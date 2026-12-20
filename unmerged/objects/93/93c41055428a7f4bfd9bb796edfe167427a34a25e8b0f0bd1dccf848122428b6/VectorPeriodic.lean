import Mathlib

namespace Q484.HeightFull
#check ZLattice.isCompact_range
#check ZLattice.isCompact_quotient
#check ZLattice.compactSpace
#check ZLattice.isBounded_fundamentalDomain
#check ZLattice.mem_fundamentalDomain
#check ZLattice.fract_mem_fundamentalDomain
#check PeriodPair.basis
#check PeriodPair.lattice
#check PeriodPair.isZLattice
#check PeriodPair.isCompact_quotient
#check ZLattice.floor
#check ZLattice.fract
#check ZLattice.coe_floor_add_fract
#check ZLattice.coe_fract
#check ZLattice.fundamentalDomain

theorem vectorPeriodic (L : PeriodPair) (f : ℂ → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ w ∈ L.lattice, ∀ z, f (z+w) = f z) (z : ℂ) : f z = f 0 := by
  have rel : ∀ x y : ℂ, (QuotientAddGroup.leftRel L.lattice.toAddSubgroup).r x y → f x = f y := by
    intro x y h
    have ha : -x + y ∈ L.lattice := QuotientAddGroup.leftRel_apply.mp h
    simpa using (hp _ ha x).symm
  let g : ℂ ⧸ L.lattice.toAddSubgroup → ℂ := Quotient.lift f rel
  have hc : Continuous g := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hd.continuous
  letI : CompactSpace (ℂ ⧸ L.lattice.toAddSubgroup) := inferInstanceAs (CompactSpace (ℂ ⧸ L.lattice))
  have hb : Bornology.IsBounded (Set.range f) := by
    apply (isCompact_range hc).isBounded.subset
    rintro _ ⟨x,rfl⟩
    exact ⟨QuotientAddGroup.mk x,rfl⟩
  exact hd.apply_eq_apply_of_bounded hb z 0

#print axioms vectorPeriodic
end Q484.HeightFull
