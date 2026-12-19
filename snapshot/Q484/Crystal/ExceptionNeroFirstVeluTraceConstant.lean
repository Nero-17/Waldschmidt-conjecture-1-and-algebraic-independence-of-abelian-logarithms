import Q484.JointCrystal.Entry75ZeroDerivative

namespace Q484.Crystal.NeroFirstCopy
open Filter Topology Q484.JointCrystal

theorem firstVeluTraceConstant (S : Set ℂ) (hs : S.Countable) (hc : IsClosed S)
    (f : ℂ → ℂ) (hd : ∀ z, z ∉ S → HasDerivAt f 0 z)
    (near : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ S)
    (lim : Tendsto f (𝓝[≠] 0) (𝓝 0)) :
    ∀ z, z ∉ S → f z = 0 := by
  obtain ⟨c,h⟩ := entry75ZeroDerivative S S hs hs (hc.union hc).isOpen_compl f
    (fun z hz => hd z (fun e => hz (Or.inl e)))
  have eq (z : ℂ) (hz : z ∉ S) : f z = c :=
    h z (fun e => e.elim hz hz)
  have ht : Tendsto f (𝓝[≠] 0) (𝓝 c) :=
    tendsto_const_nhds.congr' (near.mono fun z hz => (eq z hz).symm)
  exact fun z hz => (eq z hz).trans (tendsto_nhds_unique ht lim)

theorem firstVeluTraceConstantLattice (L : PeriodPair)
    (count : Set.Countable (L.lattice : Set ℂ))
    (f : ℂ → ℂ) (hd : ∀ z, z ∉ L.lattice → HasDerivAt f 0 z)
    (lim : Tendsto f (𝓝[≠] 0) (𝓝 0)) :
    ∀ z, z ∉ L.lattice → f z = 0 := by
  apply firstVeluTraceConstant _ count L.isClosed_lattice f hd _ lim
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
  exact fun hn h => hz ⟨h,hn⟩

#print axioms firstVeluTraceConstant
#print axioms firstVeluTraceConstantLattice
end Q484.Crystal.NeroFirstCopy
