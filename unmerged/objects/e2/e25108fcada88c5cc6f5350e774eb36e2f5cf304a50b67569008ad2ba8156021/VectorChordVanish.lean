import Q484.HeightFull.VectorChordFill
import Q484.HeightFull.VectorChordConstant
import Q484.HeightFull.VectorPeriodic
namespace Q484.HeightFull
open Filter Topology

theorem vectorChordVanish (L : PeriodPair) (f : ℂ → ℂ → ℂ)
    (symm : ∀ z w, z ∉ L.lattice → w ∉ L.lattice → z+w ∉ L.lattice → f z w = f w z)
    (odd : ∀ z w, z ∉ L.lattice → w ∉ L.lattice → z+w ∉ L.lattice → f (-z) (-w) = -f z w)
    (diff : ∀ w ∉ L.lattice, ∀ z ∉ L.lattice, z+w ∉ L.lattice →
      DifferentiableAt ℂ (fun u => f u w) z)
    (per : ∀ w ∉ L.lattice, ∀ u ∈ L.lattice, ∀ z ∉ L.lattice,
      z+w ∉ L.lattice → f (z+u) w = f z w)
    (origin : ∀ w ∉ L.lattice, ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z = f z w)
    (neg : ∀ w ∉ L.lattice, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (-w) ∧
      ∀ᶠ z in 𝓝[≠] (-w), g z = f z w)
    (z w : ℂ) (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hzw : z+w ∉ L.lattice) :
    f z w = 0 := by
  refine vectorChordConstant L.lattice.toAddSubgroup
    (countable_of_Lindelof_of_discrete (X := L.lattice)) f symm odd ?_ z w hz hw hzw
  intro v hv
  obtain ⟨g,hg,eg⟩ := origin v hv
  obtain ⟨h,hh,eh⟩ := neg v hv
  obtain ⟨F,d,p,b⟩ := vectorChordFill L v hv (fun u => f u v) g h (diff v hv)
    (per v hv) hg.differentiableAt (eg.mono fun _ e => e.symm)
    hh.differentiableAt (eh.mono fun _ e => e.symm)
  exact ⟨F 0,fun u hu huv => (b u hu huv).symm.trans (vectorPeriodic L F d p u)⟩

#print axioms vectorChordVanish
end Q484.HeightFull
