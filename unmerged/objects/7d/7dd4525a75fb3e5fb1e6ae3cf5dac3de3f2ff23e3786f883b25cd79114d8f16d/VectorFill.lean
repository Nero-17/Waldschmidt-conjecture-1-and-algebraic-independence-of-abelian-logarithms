import Q484.HeightFull.VectorComplex
namespace Q484.HeightFull
open Filter
open scoped Topology Classical PeriodPair

theorem vectorFill (L : PeriodPair) (f g : ℂ → ℂ)
    (hd : ∀ z ∉ L.lattice, DifferentiableAt ℂ f z)
    (hp : ∀ w ∈ L.lattice, ∀ z ∉ L.lattice, f (z+w) = f z)
    (hg : DifferentiableAt ℂ g 0) (he : f =ᶠ[𝓝[≠] 0] g) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ w ∈ L.lattice, ∀ z, F (z+w) = F z) ∧ ∀ z ∉ L.lattice, F z = f z := by
  let F := fun z => if z ∈ L.lattice then g 0 else f z
  have per : ∀ w ∈ L.lattice, ∀ z, F (z+w) = F z := by
    intro w hw z
    by_cases hz : z ∈ L.lattice
    · simp [F,hz,L.lattice.add_mem hz hw]
    · have hn : z+w ∉ L.lattice := fun h => hz (by simpa using L.lattice.sub_mem h hw)
      simp [F,hz,hn,hp w hw z hz]
  refine ⟨F,?_,per,fun z hz => if_neg hz⟩
  have h0 : DifferentiableAt ℂ F 0 := by
    apply hg.congr_of_eventuallyEq
    rw [eventuallyEq_nhdsWithin_iff] at he
    filter_upwards [he,L.compl_lattice_sdiff_singleton_mem_nhds 0] with z h hz
    by_cases hzero : z = 0
    · simp [F,hzero]
    · have hn : z ∉ L.lattice := fun a => hz ⟨a,hzero⟩
      exact (if_neg hn).trans (h hzero)
  intro z
  by_cases hz : z ∈ L.lattice
  · have hh : DifferentiableAt ℂ F (z-z) := by simpa using h0
    apply (hh.comp (f := fun t : ℂ => t-z) z (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
    exact Eventually.of_forall fun t => by simpa [Function.comp_def] using per z hz (t-z)
  · apply (hd z hz).congr_of_eventuallyEq
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with t ht
    exact if_neg ht

#print axioms vectorFill
end Q484.HeightFull

